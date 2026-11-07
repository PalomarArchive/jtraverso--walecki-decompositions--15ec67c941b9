# Walecki's decompositions of complete graphs in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

A Lean 4 / Mathlib proof of Walecki's theorem, which Lucas reported in *Récréations mathématiques*,
vol. II (1883): the complete graph on `2m + 1` vertices is the edge-disjoint union of `m`
Hamiltonian cycles, and the complete graph on `2m` vertices is the edge-disjoint union of `m`
Hamiltonian paths.

## Statements (`WaleckiChallenge.lean`, namespace `WaleckiDecomposition`)

```lean
theorem hamiltonian_cycles_odd (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 2 * m + 1) :
    ∃ (v : V) (c : Fin m → (⊤ : SimpleGraph V).Walk v v),
      (∀ i, (c i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
      ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, ∃ i, e ∈ (c i).edges

theorem hamiltonian_paths_even (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 2 * m) :
    ∃ (u w : Fin m → V) (p : ∀ i, (⊤ : SimpleGraph V).Walk (u i) (w i)),
      (∀ i, (p i).IsHamiltonian) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (p i).edges, e ∉ (p j).edges) ∧
      ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, ∃ i, e ∈ (p i).edges
```

## Proof (`Walecki/`)

* `Basic.lean`: on `ZMod (2m)`, the zig-zag path `i, i+1, i−1, i+2, i−2, …, i+m` for `0 ≤ i < m`.
  * Each path is Hamiltonian: its `2m` vertices are distinct.
  * Each edge `{x, y}` of the `i`-th path has `x + y ∈ {2i, 2i+1}`, so the paths are pairwise
    edge-disjoint.
  * Since `m (2m − 1) = C(2m, 2)`, the paths cover every edge.
* `Main.lean`: closing each path through a new vertex `none` of `Option (ZMod (2m))` gives `m`
  Hamiltonian cycles of `K_{2m+1}`. Both decompositions are then carried to an arbitrary vertex
  type along an equivalence, using Mathlib's `IsHamiltonian.map` and `IsHamiltonianCycle.map`.

## Building

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`:

```
lake exe cache get
lake build
```

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
