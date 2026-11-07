/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic

/-!
# Walecki's zig-zag paths

On `ZMod (2m)`, the zig-zag sequence `0, 1, -1, 2, -2, …, m-1, -(m-1), m` shifted by `i`
(`0 ≤ i < m`) gives `m` Hamiltonian paths of `K_{2m}` whose edge sets partition the edges.
An edge `{x, y}` of the `i`-th path has `x + y ∈ {2i, 2i+1}`, which gives disjointness;
the count `m (2m-1) = C(2m, 2)` gives the covering.
-/

@[expose] public section

namespace Walecki

open SimpleGraph Finset

/-! ### Walks along a sequence in a complete graph -/

section WalkOf

variable {V : Type*}

/-- The walk `f 0, f 1, …, f n` in the complete graph. -/
def walkOf (f : ℕ → V) (N : ℕ) (hf : ∀ k < N, f k ≠ f (k + 1)) :
    (n : ℕ) → n ≤ N → (⊤ : SimpleGraph V).Walk (f 0) (f n)
  | 0, _ => Walk.nil
  | n + 1, h => (walkOf f N hf n (by omega)).concat ((top_adj _ _).mpr (hf n (by omega)))

theorem support_walkOf (f : ℕ → V) (N : ℕ) (hf : ∀ k < N, f k ≠ f (k + 1)) :
    ∀ n (h : n ≤ N), (walkOf f N hf n h).support = (List.range (n + 1)).map f
  | 0, _ => by simp [walkOf]
  | n + 1, h => by
    rw [walkOf, Walk.support_concat, support_walkOf f N hf n (by omega)]
    simp [List.range_succ]

theorem edges_walkOf (f : ℕ → V) (N : ℕ) (hf : ∀ k < N, f k ≠ f (k + 1)) :
    ∀ n (h : n ≤ N), (walkOf f N hf n h).edges = (List.range n).map fun k => s(f k, f (k + 1))
  | 0, _ => by simp [walkOf]
  | n + 1, h => by
    rw [walkOf, Walk.edges_concat, edges_walkOf f N hf n (by omega), List.concat_eq_append]
    simp [List.range_succ]

end WalkOf

/-! ### The zig-zag sequence -/

/-- `0, 1, -1, 2, -2, …`: `zz (2t) = -t`, `zz (2t+1) = t+1`. -/
def zz (j : ℕ) : ℤ := if j % 2 = 0 then -((j / 2 : ℕ) : ℤ) else (((j + 1) / 2 : ℕ) : ℤ)

theorem zz_add_succ (k : ℕ) : zz k + zz (k + 1) = ((k + 1) % 2 : ℕ) := by
  unfold zz; split_ifs <;> omega

theorem zz_bounds (m j : ℕ) (hj : j < 2 * m) : -((m : ℤ) - 1) ≤ zz j ∧ zz j ≤ m := by
  unfold zz; split_ifs <;> constructor <;> omega

theorem zz_injective {j k : ℕ} (h : zz j = zz k) : j = k := by
  unfold zz at h; split_ifs at h <;> omega

theorem zz_last (m : ℕ) (hm : 1 ≤ m) : zz (2 * m - 1) = m := by
  unfold zz; split_ifs <;> omega

/-! ### The zig-zag paths in `ZMod (2m)` -/

variable (m : ℕ)

/-- The `j`-th vertex of the `i`-th zig-zag path. -/
def pt (i : ℕ) (j : ℕ) : ZMod (2 * m) := ((zz j + i : ℤ) : ZMod (2 * m))

theorem intCast_eq_iff_of_abs_lt {a b : ℤ} (hab : |a - b| < 2 * m) :
    ((a : ℤ) : ZMod (2 * m)) = (b : ZMod (2 * m)) ↔ a = b := by
  constructor
  · intro h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have h' : ((2 * m : ℕ) : ℤ) ∣ a - b := by
      have := dvd_neg.mpr h; rwa [neg_sub] at this
    have := Int.eq_zero_of_abs_lt_dvd h' (by push_cast; exact hab)
    linarith
  · rintro rfl; rfl

theorem pt_injective (i : ℕ) {j k : ℕ} (hj : j < 2 * m) (hk : k < 2 * m)
    (h : pt m i j = pt m i k) : j = k := by
  unfold pt at h
  have bj := zz_bounds m j hj
  have bk := zz_bounds m k hk
  rw [intCast_eq_iff_of_abs_lt m (by rw [abs_lt]; constructor <;> linarith)] at h
  exact zz_injective (by linarith)

theorem pt_ne_succ (hm : 1 ≤ m) (i : ℕ) : ∀ k < 2 * m - 1, pt m i k ≠ pt m i (k + 1) :=
  fun k hk h => by have := pt_injective m i (by omega) (by omega) h; omega

/-- The `i`-th zig-zag path, from `i` to `i + m`. -/
def zpath (hm : 1 ≤ m) (i : ℕ) : (⊤ : SimpleGraph (ZMod (2 * m))).Walk (pt m i 0) (pt m i (2 * m - 1)) :=
  walkOf (pt m i) (2 * m - 1) (pt_ne_succ m hm i) (2 * m - 1) le_rfl

theorem zpath_support (hm : 1 ≤ m) (i : ℕ) :
    (zpath m hm i).support = (List.range (2 * m)).map (pt m i) := by
  rw [zpath, support_walkOf, Nat.sub_add_cancel (by omega)]

theorem zpath_edges (hm : 1 ≤ m) (i : ℕ) :
    (zpath m hm i).edges = (List.range (2 * m - 1)).map fun k => s(pt m i k, pt m i (k + 1)) := by
  rw [zpath, edges_walkOf]

theorem zpath_support_nodup (hm : 1 ≤ m) (i : ℕ) : (zpath m hm i).support.Nodup := by
  rw [zpath_support]
  refine List.Nodup.map_on (fun j hj k hk h => ?_) List.nodup_range
  exact pt_injective m i (List.mem_range.mp hj) (List.mem_range.mp hk) h

theorem zpath_isPath (hm : 1 ≤ m) (i : ℕ) : (zpath m hm i).IsPath :=
  Walk.IsPath.mk' (zpath_support_nodup m hm i)

theorem zpath_isHamiltonian (hm : 1 ≤ m) (i : ℕ) : (zpath m hm i).IsHamiltonian := by
  have : NeZero (2 * m) := ⟨by omega⟩
  intro v
  apply List.count_eq_one_of_mem (zpath_support_nodup m hm i)
  -- the support has `2m` distinct elements, so it is everything
  have hcard : (zpath m hm i).support.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup (zpath_support_nodup m hm i), zpath_support, List.length_map,
      List.length_range, ZMod.card]
  have := Finset.mem_univ v
  rw [← hcard, List.mem_toFinset] at this
  exact this

/-- The sum of the endpoints of an edge. -/
def esum : Sym2 (ZMod (2 * m)) → ZMod (2 * m) := Sym2.lift ⟨fun x y => x + y, fun x y => add_comm x y⟩

theorem esum_zpath (hm : 1 ≤ m) (i : ℕ) {e : Sym2 (ZMod (2 * m))} (he : e ∈ (zpath m hm i).edges) :
    ∃ ε : ℕ, ε < 2 ∧ esum m e = ((2 * i + ε : ℤ) : ZMod (2 * m)) := by
  rw [zpath_edges, List.mem_map] at he
  obtain ⟨k, -, rfl⟩ := he
  refine ⟨(k + 1) % 2, Nat.mod_lt _ (by norm_num), ?_⟩
  simp only [esum, Sym2.lift_mk, pt]
  push_cast
  rw [show (zz k : ZMod (2 * m)) + i + (zz (k + 1) + i) = ((zz k + zz (k + 1) : ℤ) : ZMod (2 * m))
    + 2 * i by push_cast; ring, zz_add_succ]
  push_cast; ring

theorem zpath_edges_disjoint (hm : 1 ≤ m) {i i' : ℕ} (hi : i < m) (hi' : i' < m) (hne : i ≠ i')
    {e : Sym2 (ZMod (2 * m))} (he : e ∈ (zpath m hm i).edges) : e ∉ (zpath m hm i').edges := by
  intro he'
  obtain ⟨ε, hε, h1⟩ := esum_zpath m hm i he
  obtain ⟨ε', hε', h2⟩ := esum_zpath m hm i' he'
  rw [h1] at h2
  rw [intCast_eq_iff_of_abs_lt m (by
    rw [abs_lt]; constructor <;> omega)] at h2
  omega

theorem zpath_edges_nodup (hm : 1 ≤ m) (i : ℕ) : (zpath m hm i).edges.Nodup :=
  (zpath_isPath m hm i).isTrail.edges_nodup

theorem zpath_edges_length (hm : 1 ≤ m) (i : ℕ) : (zpath m hm i).edges.length = 2 * m - 1 := by
  rw [zpath_edges, List.length_map, List.length_range]

/-- Every edge of `K_{2m}` is on one of the zig-zag paths. -/
theorem zpath_cover (hm : 1 ≤ m) (e : Sym2 (ZMod (2 * m)))
    (he : e ∈ (⊤ : SimpleGraph (ZMod (2 * m))).edgeSet) :
    ∃ i < m, e ∈ (zpath m hm i).edges := by
  classical
  have : NeZero (2 * m) := ⟨by omega⟩
  set E := (range m).biUnion fun i => (zpath m hm i).edges.toFinset with hE
  have hsub : E ⊆ (⊤ : SimpleGraph (ZMod (2 * m))).edgeFinset := by
    intro x hx
    rw [hE, mem_biUnion] at hx
    obtain ⟨i, -, hx⟩ := hx
    rw [List.mem_toFinset] at hx
    rw [mem_edgeFinset]
    exact Walk.edges_subset_edgeSet _ hx
  have hcardE : E.card = m * (2 * m - 1) := by
    rw [hE, card_biUnion]
    · rw [sum_congr rfl fun i _ => by
        rw [List.toFinset_card_of_nodup (zpath_edges_nodup m hm i), zpath_edges_length]]
      rw [sum_const, card_range, smul_eq_mul]
    · intro i hi i' hi' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      rw [List.mem_toFinset] at hx hx'
      exact zpath_edges_disjoint m hm (mem_range.mp hi) (mem_range.mp hi') hne hx hx'
  have htop : (⊤ : SimpleGraph (ZMod (2 * m))).edgeFinset.card = m * (2 * m - 1) := by
    rw [card_edgeFinset_top_eq_card_choose_two, ZMod.card, Nat.choose_two_right]
    rw [show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring]
    omega
  have heq : E = (⊤ : SimpleGraph (ZMod (2 * m))).edgeFinset :=
    eq_of_subset_of_card_le hsub (by rw [htop, hcardE])
  have : e ∈ E := by rw [heq, mem_edgeFinset]; exact he
  rw [hE, mem_biUnion] at this
  obtain ⟨i, hi, hx⟩ := this
  exact ⟨i, mem_range.mp hi, List.mem_toFinset.mp hx⟩

theorem pt_zero (i : ℕ) : pt m i 0 = (i : ZMod (2 * m)) := by
  simp [pt, zz]

theorem pt_last (hm : 1 ≤ m) (i : ℕ) : pt m i (2 * m - 1) = ((i + m : ℕ) : ZMod (2 * m)) := by
  rw [pt, zz_last m hm]; push_cast; ring

end Walecki
