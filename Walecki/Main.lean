/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Walecki.Basic

/-!
# Walecki's decompositions of complete graphs

* `hamiltonian_paths_even`: `K_{2m}` is the edge-disjoint union of `m` Hamiltonian paths.
* `hamiltonian_cycles_odd`: `K_{2m+1}` is the edge-disjoint union of `m` Hamiltonian cycles
  (the zig-zag paths on `ZMod (2m)` closed through a new vertex `∞ = none`).
-/

@[expose] public section

namespace Walecki

open SimpleGraph Finset Function

/-- An injective map induces a homomorphism of complete graphs. -/
def topHom {α β : Type*} (f : α → β) (hf : Injective f) :
    (⊤ : SimpleGraph α) →g (⊤ : SimpleGraph β) where
  toFun := f
  map_rel' {a b} h := by
    rw [top_adj] at h ⊢
    exact hf.ne h

@[simp] theorem topHom_apply {α β : Type*} (f : α → β) (hf : Injective f) (x : α) :
    topHom f hf x = f x := rfl

variable (m : ℕ) (hm : 1 ≤ m)

theorem natCast_eq_iff {a b : ℕ} (ha : a < 2 * m) (hb : b < 2 * m) :
    (a : ZMod (2 * m)) = (b : ZMod (2 * m)) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-! ### Cycles of `K_{2m+1}` on `Option (ZMod (2m))` -/

/-- The zig-zag path, moved to `Option (ZMod (2m))`. -/
def zpathS (i : ℕ) :
    (⊤ : SimpleGraph (Option (ZMod (2 * m)))).Walk (some (pt m i 0)) (some (pt m i (2 * m - 1))) :=
  ((zpath m hm i).map (topHom some (Option.some_injective _))).copy
    (topHom_apply some _ (pt m i 0)) (topHom_apply some _ (pt m i (2 * m - 1)))

theorem zpathS_support (i : ℕ) : (zpathS m hm i).support = (zpath m hm i).support.map some := by
  rw [zpathS, Walk.support_copy, Walk.support_map]; rfl

theorem zpathS_edges (i : ℕ) :
    (zpathS m hm i).edges = (zpath m hm i).edges.map (Sym2.map some) := by
  rw [zpathS, Walk.edges_copy, Walk.edges_map]; rfl

/-- The zig-zag path in `Option (ZMod (2m))`, followed by the edge to `none`. -/
def inner (i : ℕ) : (⊤ : SimpleGraph (Option (ZMod (2 * m)))).Walk (some (pt m i 0)) none :=
  (zpathS m hm i).concat ((top_adj _ _).mpr (Option.some_ne_none _))

/-- The `i`-th Walecki cycle through `none`. -/
def zcycle (i : ℕ) : (⊤ : SimpleGraph (Option (ZMod (2 * m)))).Walk none none :=
  Walk.cons ((top_adj _ _).mpr (Option.some_ne_none _).symm) (inner m hm i)

theorem inner_support (i : ℕ) :
    (inner m hm i).support = (zpath m hm i).support.map some ++ [none] := by
  rw [inner, Walk.support_concat, zpathS_support]

theorem inner_edges (i : ℕ) :
    (inner m hm i).edges = (zpath m hm i).edges.map (Sym2.map some) ++
      [s(some (pt m i (2 * m - 1)), none)] := by
  rw [inner, Walk.edges_concat, zpathS_edges, List.concat_eq_append]

theorem zcycle_edges (i : ℕ) :
    (zcycle m hm i).edges = s(none, some (pt m i 0)) ::
      ((zpath m hm i).edges.map (Sym2.map some) ++ [s(some (pt m i (2 * m - 1)), none)]) := by
  rw [zcycle, Walk.edges_cons, inner_edges]

theorem none_notMem_map {e : Sym2 (ZMod (2 * m))} : none ∉ Sym2.map some e := by
  rw [Sym2.mem_map]
  rintro ⟨a, -, h⟩
  exact Option.some_ne_none a h

theorem inner_isPath (i : ℕ) : (inner m hm i).IsPath := by
  rw [Walk.isPath_def, inner_support, List.nodup_append]
  refine ⟨(zpath_support_nodup m hm i).map (Option.some_injective _), List.nodup_singleton _, ?_⟩
  intro a ha b hb hab
  rw [List.mem_singleton] at hb
  subst hb hab
  rw [List.mem_map] at ha
  obtain ⟨x, -, hx⟩ := ha
  exact Option.some_ne_none x hx

include hm in
theorem pt_zero_ne_last (i : ℕ) : pt m i 0 ≠ pt m i (2 * m - 1) := by
  intro h
  have := pt_injective m i (by omega) (by omega) h
  omega

theorem zcycle_isCycle (i : ℕ) : (zcycle m hm i).IsCycle := by
  rw [zcycle, Walk.cons_isCycle_iff]
  refine ⟨inner_isPath m hm i, ?_⟩
  rw [inner_edges, List.mem_append, List.mem_map, List.mem_singleton]
  rintro (⟨e, -, he⟩ | he)
  · exact none_notMem_map m (he ▸ Sym2.mem_mk_left _ _)
  · rw [Sym2.eq_swap, Sym2.eq_iff] at he
    rcases he with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact pt_zero_ne_last m hm i (Option.some_injective _ h1)
    · simp at h1

theorem zcycle_length (i : ℕ) : (zcycle m hm i).length = 2 * m + 1 := by
  rw [← Walk.length_edges, zcycle_edges]
  simp only [List.length_cons, List.length_append, List.length_map, List.length_nil,
    zpath_edges_length]
  omega

theorem zcycle_isHamiltonianCycle (i : ℕ) : (zcycle m hm i).IsHamiltonianCycle := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨zcycle_isCycle m hm i, ?_⟩
  rw [zcycle_length, Fintype.card_option, ZMod.card]

theorem zcycle_edges_disjoint {i i' : ℕ} (hi : i < m) (hi' : i' < m) (hne : i ≠ i')
    {e : Sym2 (Option (ZMod (2 * m)))} (he : e ∈ (zcycle m hm i).edges) :
    e ∉ (zcycle m hm i').edges := by
  have h0 : ∀ j, pt m j 0 = ((j : ℕ) : ZMod (2 * m)) := fun j => pt_zero m j
  have hl : ∀ j, pt m j (2 * m - 1) = ((j + m : ℕ) : ZMod (2 * m)) := fun j => pt_last m hm j
  rw [zcycle_edges, List.mem_cons, List.mem_append, List.mem_map, List.mem_singleton] at he ⊢
  push Not
  rcases he with rfl | ⟨e₀, he₀, rfl⟩ | rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h0, h0] at h
        exact hne ((natCast_eq_iff m (by omega) (by omega)).mp (Option.some_injective _ h))
      · simp at h
    · intro e₀ _ h
      exact none_notMem_map m (h ▸ Sym2.mem_mk_left _ _)
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · simp at h
      · rw [h0, hl] at h
        have := (natCast_eq_iff m (by omega) (by omega)).mp (Option.some_injective _ h)
        omega
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      exact none_notMem_map m (h ▸ Sym2.mem_mk_left _ _)
    · intro e₁ he₁ h
      have := Sym2.map.injective (Option.some_injective _) h
      subst this
      exact zpath_edges_disjoint m hm hi hi' hne he₀ he₁
    · intro h
      exact none_notMem_map m (h ▸ Sym2.mem_mk_right _ _)
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      · simp at h
      · rw [hl, h0] at h
        have := (natCast_eq_iff m (by omega) (by omega)).mp (Option.some_injective _ h)
        omega
    · intro e₀ _ h
      exact none_notMem_map m (h ▸ Sym2.mem_mk_right _ _)
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · rw [hl, hl] at h
        have := (natCast_eq_iff m (by omega) (by omega)).mp (Option.some_injective _ h)
        omega
      · simp at h

theorem zcycle_cover (e : Sym2 (Option (ZMod (2 * m))))
    (he : e ∈ (⊤ : SimpleGraph (Option (ZMod (2 * m)))).edgeSet) :
    ∃ i < m, e ∈ (zcycle m hm i).edges := by
  have : NeZero (2 * m) := ⟨by omega⟩
  -- edges at `none`
  have hstar : ∀ b : ZMod (2 * m), ∃ i < m, s(none, some b) ∈ (zcycle m hm i).edges := by
    intro b
    have hb : b = ((b.val : ℕ) : ZMod (2 * m)) := (ZMod.natCast_zmod_val b).symm
    have hbv : b.val < 2 * m := ZMod.val_lt b
    by_cases hlt : b.val < m
    · refine ⟨b.val, hlt, ?_⟩
      rw [show s(none, some b) = s(none, some (pt m b.val 0)) by rw [pt_zero, ← hb], zcycle_edges]
      exact List.mem_cons_self
    · refine ⟨b.val - m, by omega, ?_⟩
      rw [show s(none, some b) = s(some (pt m (b.val - m) (2 * m - 1)), none) by
        rw [pt_last m hm, show b.val - m + m = b.val by omega, ← hb, Sym2.eq_swap], zcycle_edges]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  induction e using Sym2.ind with
  | h x y =>
    rw [mem_edgeSet, top_adj] at he
    rcases x with _ | a <;> rcases y with _ | b
    · exact absurd rfl he
    · exact hstar b
    · obtain ⟨i, hi, h⟩ := hstar a
      exact ⟨i, hi, by rw [Sym2.eq_swap]; exact h⟩
    · have hab : a ≠ b := fun h => he (h ▸ rfl)
      obtain ⟨i, hi, h⟩ := zpath_cover m hm s(a, b) (by rw [mem_edgeSet, top_adj]; exact hab)
      refine ⟨i, hi, ?_⟩
      rw [zcycle_edges]
      refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨s(a, b), h, ?_⟩))
      rfl

/-! ### Transport to an arbitrary vertex type -/

theorem map_edges_disjoint {α β : Type*} (f : α → β) (hf : Injective f)
    {l l' : List (Sym2 α)} (h : ∀ e ∈ l, e ∉ l') :
    ∀ e ∈ l.map (Sym2.map f), e ∉ l'.map (Sym2.map f) := by
  intro e he he'
  rw [List.mem_map] at he he'
  obtain ⟨a, ha, rfl⟩ := he
  obtain ⟨b, hb, hab⟩ := he'
  rw [Sym2.map.injective hf hab] at hb
  exact h a ha hb

theorem mem_edges_map {α β : Type*} (f : (⊤ : SimpleGraph α) →g (⊤ : SimpleGraph β)) {u v : α}
    (p : (⊤ : SimpleGraph α).Walk u v) (e : Sym2 β) :
    e ∈ (p.map f).edges ↔ ∃ e' ∈ p.edges, Sym2.map f e' = e := by
  rw [Walk.edges_map, List.mem_map]

theorem map_walk_edges_disjoint {α β : Type*} (f : α → β) (hf : Injective f) {u v u' v' : α}
    (p : (⊤ : SimpleGraph α).Walk u v) (q : (⊤ : SimpleGraph α).Walk u' v')
    (h : ∀ e ∈ p.edges, e ∉ q.edges) :
    ∀ e ∈ (p.map (topHom f hf)).edges, e ∉ (q.map (topHom f hf)).edges := by
  rw [Walk.edges_map, Walk.edges_map]
  exact map_edges_disjoint f hf h

/-- **Walecki.** `K_{2m+1}` is the edge-disjoint union of `m` Hamiltonian cycles. -/
theorem hamiltonian_cycles_odd {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 2 * m + 1) :
    ∃ (v : V) (c : Fin m → (⊤ : SimpleGraph V).Walk v v),
      (∀ i, (c i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
      ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, ∃ i, e ∈ (c i).edges := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := this
    refine ⟨v, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeSet, top_adj] at he
      exact absurd (Fintype.card_le_one_iff.mp (by omega) x y) he
  have : NeZero (2 * m) := ⟨by omega⟩
  let eqv : Option (ZMod (2 * m)) ≃ V := Fintype.equivOfCardEq (by
    rw [Fintype.card_option, ZMod.card, hV])
  let φ := topHom eqv eqv.injective
  refine ⟨eqv none, fun i => (zcycle m hm i).map φ, fun i => ?_, ?_, ?_⟩
  · exact (zcycle_isHamiltonianCycle m hm i).map (show Bijective φ from eqv.bijective)
  · intro i j hij
    exact map_walk_edges_disjoint eqv eqv.injective _ _ fun e he =>
      zcycle_edges_disjoint m hm i.2 j.2 (fun h => hij (Fin.ext h)) he
  · intro e he
    have he' : Sym2.map eqv.symm e ∈ (⊤ : SimpleGraph (Option (ZMod (2 * m)))).edgeSet := by
      induction e using Sym2.ind with
      | h x y =>
        rw [mem_edgeSet, top_adj] at he
        rw [Sym2.map_mk, mem_edgeSet, top_adj]
        exact fun h => he (eqv.symm.injective h)
    obtain ⟨i, hi, h⟩ := zcycle_cover m hm _ he'
    refine ⟨⟨i, hi⟩, ?_⟩
    refine (mem_edges_map φ _ e).mpr ⟨_, h, ?_⟩
    have hid : (⇑φ ∘ ⇑eqv.symm) = id := funext fun x => eqv.apply_symm_apply x
    rw [Sym2.map_map, hid, Sym2.map_id, id]

/-- **Walecki.** `K_{2m}` is the edge-disjoint union of `m` Hamiltonian paths. -/
theorem hamiltonian_paths_even {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 2 * m) :
    ∃ (u w : Fin m → V) (p : ∀ i, (⊤ : SimpleGraph V).Walk (u i) (w i)),
      (∀ i, (p i).IsHamiltonian) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (p i).edges, e ∉ (p j).edges) ∧
      ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, ∃ i, e ∈ (p i).edges := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
      exact this.elim x
  have : NeZero (2 * m) := ⟨by omega⟩
  let eqv : ZMod (2 * m) ≃ V := Fintype.equivOfCardEq (by rw [ZMod.card, hV])
  let φ := topHom eqv eqv.injective
  refine ⟨fun i => eqv (pt m i 0), fun i => eqv (pt m i (2 * m - 1)),
    fun i => (zpath m hm i).map φ, fun i => ?_, ?_, ?_⟩
  · exact (zpath_isHamiltonian m hm i).map φ (show Bijective φ from eqv.bijective)
  · intro i j hij
    exact map_walk_edges_disjoint eqv eqv.injective _ _ fun e he =>
      zpath_edges_disjoint m hm i.2 j.2 (fun h => hij (Fin.ext h)) he
  · intro e he
    have he' : Sym2.map eqv.symm e ∈ (⊤ : SimpleGraph (ZMod (2 * m))).edgeSet := by
      induction e using Sym2.ind with
      | h x y =>
        rw [mem_edgeSet, top_adj] at he
        rw [Sym2.map_mk, mem_edgeSet, top_adj]
        exact fun h => he (eqv.symm.injective h)
    obtain ⟨i, hi, h⟩ := zpath_cover m hm _ he'
    refine ⟨⟨i, hi⟩, ?_⟩
    refine (mem_edges_map φ _ e).mpr ⟨_, h, ?_⟩
    have hid : (⇑φ ∘ ⇑eqv.symm) = id := funext fun x => eqv.apply_symm_apply x
    rw [Sym2.map_map, hid, Sym2.map_id, id]

end Walecki
