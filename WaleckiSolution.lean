/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Walecki.Main

/-!
# Proofs of the statements in `WaleckiChallenge.lean`

From `Walecki.hamiltonian_cycles_odd` and `Walecki.hamiltonian_paths_even` (`Walecki/Main.lean`):
the zig-zag paths `i, i+1, i-1, i+2, i-2, …, i+m` on `ZMod (2m)` (`Walecki/Basic.lean`), closed
through a new vertex for `K_{2m+1}`, transported to `V` along an equivalence.
-/

@[expose] public section

namespace WaleckiDecomposition

open SimpleGraph

/-- **Walecki.** For every `m`, the complete graph on `2m+1` vertices is the edge-disjoint union of
`m` Hamiltonian cycles. -/
theorem hamiltonian_cycles_odd (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 2 * m + 1) :
    ∃ (v : V) (c : Fin m → (⊤ : SimpleGraph V).Walk v v),
      (∀ i, (c i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
      ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, ∃ i, e ∈ (c i).edges :=
  Walecki.hamiltonian_cycles_odd m hV

/-- **Walecki.** For every `m`, the complete graph on `2m` vertices is the edge-disjoint union of
`m` Hamiltonian paths. -/
theorem hamiltonian_paths_even (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 2 * m) :
    ∃ (u w : Fin m → V) (p : ∀ i, (⊤ : SimpleGraph V).Walk (u i) (w i)),
      (∀ i, (p i).IsHamiltonian) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (p i).edges, e ∉ (p j).edges) ∧
      ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, ∃ i, e ∈ (p i).edges :=
  Walecki.hamiltonian_paths_even m hV

end WaleckiDecomposition
