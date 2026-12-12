-- Prove2me | Theorems.hex_47.hex_61.Thm_RandAKR_equation_2
-- name    : RandAKR.equation_2
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:23:23.30603+00:00
-- url     : https://prove2.me/theorems/47614be1-649a-59fb-b4de-fd3d9aaf1f29
-- title:
--   Equation (2) — adding $k$ cells in one column requires $k>u-3T/v$
-- statement:
--   Let $g$ be an increasing property of bipartite graphs with $p$ rows and $q$ columns, and let $T=R_{1/3}(g)$. A *symmetric restriction* leaves free the cells of a rectangle $A\times B$, fixes all other cells, and is invariant under every permutation of the free rows $A$ and of the free columns $B$.
--
--   In a symmetric restriction on either sign, take a set of $u$ free rows and a set of $v$ free columns. Let $H$ be a negative graph that is empty on the $u\times v$ rectangle they span and invariant under all permutations of these rows and of these columns.
--
--   1. If adding $k$ cells of the rectangle in one of its columns to $H$ suffices for acceptance, then
--   $$k\ >\ u-\frac{3T}v .$$
--   2. If adding $k$ cells of the rectangle in one of its rows to $H$ suffices for acceptance, then $k>v-3T/u$.
--
--   The estimate shows that an indispensable line of a minterm contains many cells; Lemmas 13 and 15 both rest on it.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 9, Section 6.1, eq. (2) and its transposed form

import Mathlib
import Definitions.hex_ea.hex_55.Def_RandAKR_Bipartite

namespace RandAKR
theorem equation_2 {p q : ℕ} (g : Set (Fin p × Fin q) → Bool)
    (hprop : IsBipartiteProperty g) (hmono : Monotone g)
    (ρ : Restriction (Set (Fin p × Fin q))) (A : Finset (Fin p)) (B : Finset (Fin q))
    (hρ : IsSymmetric g ρ A B) (s : Bool)
    (A' : Finset (Fin p)) (hA' : A' ⊆ A) (B' : Finset (Fin q)) (hB' : B' ⊆ B)
    (H : Set (Fin p × Fin q)) (hH : H ⊆ ρ.free) (hneg : ¬ ρ.Accepts g s H)
    (hempty : Disjoint H (rect A' B'))
    (hinv : ∀ (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)),
      (∀ u, u ∉ A' → σ u = u) → (∀ v, v ∉ B' → τ v = v) → Prod.map σ τ '' H = H) :
    (∀ v ∈ B', ∀ K ⊆ A', ρ.Accepts g s (H ∪ rect K {v}) →
      (A'.card : ℝ) - 3 * R g / B'.card < K.card) ∧
    ∀ u ∈ A', ∀ K ⊆ B', ρ.Accepts g s (H ∪ rect {u} K) →
      (B'.card : ℝ) - 3 * R g / A'.card < K.card := by sorry
end RandAKR
