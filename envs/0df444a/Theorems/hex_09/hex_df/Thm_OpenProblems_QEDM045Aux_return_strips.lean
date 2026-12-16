-- Prove2me | Theorems.hex_09.hex_df.Thm_OpenProblems_QEDM045Aux_return_strips
-- name    : OpenProblems.QEDM045Aux.return_strips
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T09:06:07.596972+00:00
-- url     : https://prove2.me/theorems/09dfe492-a536-5ee2-990b-3f6bd2aab4e6
-- title:
--   Symmetric ABC flow: two return strips with local time separation
-- statement:
--   Let Φ be a lifted flow of the symmetric ABC vector field. Find two labeled return strips and a family of crossing sets with the following properties.
--
--   * Choose a positive integer T, positive ε and δ, a nonnegative W and branch times $L_i>0$ with $L_i+W\le T$ for $i=0,1$.
--   * The strips $R_i$ are subsets of $\mathbb R^3$. The family P consists of nonempty subsets of $\mathbb R^3$, at least one wholly in the fundamental box. One may use lifted copies of crossing arcs, so later crossings need not stay in the initial box.
--   * For each $A\in P$ and either i, there is $B\in P$ such that every point in B is reached from some point in $A\cap R_i$ in a time in $[L_i,L_i+W]$. This time may depend on the point.
--   * For $x\in R_i,y\in R_j$, take offsets $-1\le u\le 0$ and $|u-v|\le\delta+W$. If the torus distance between $\Phi_u x$ and $\Phi_v y$ is at most ε, require $i=j$ and $|u-v|\le\delta$.
--
--   The last condition is local in time. For example, one could seek compact strip representatives whose flow segments avoid identifications for different labels or for relative offsets from δ through δ+W. The crossing and separation conditions for this specific flow remain conjectural.
-- source:
--   Proposed sufficient geometric condition for OpenProblems.QEDM045.claim. Original reduction for QED-M045, https://floration.github.io/QED/#QED-M045. Existence of these strips is open.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux

open OpenProblems.QEDM045

theorem return_strips (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) :
    ∃ (T : ℕ) (ε δ W : ℝ) (L : Bool → ℝ) (R : Bool → Set R3) (P : Set (Set R3)),
      1 ≤ T ∧ 0 < ε ∧ 0 < δ ∧ 0 ≤ W ∧
      (∀ i, 0 < L i ∧ L i + W ≤ (T : ℝ)) ∧
      (∃ A ∈ P, ∀ x ∈ A, InBox x) ∧
      (∀ A ∈ P, Set.Nonempty A) ∧
      (∀ A ∈ P, ∀ i, ∃ B ∈ P, ∀ y ∈ B, ∃ x ∈ A, x ∈ R i ∧
        ∃ t ∈ Set.Icc (L i) (L i + W), Φ t x = y) ∧
      (∀ i j, ∀ x ∈ R i, ∀ y ∈ R j, ∀ u ∈ Set.Icc (-1 : ℝ) 0, ∀ v : ℝ,
        |u - v| ≤ δ + W → torusDist (Φ u x) (Φ v y) ≤ ε →
        i = j ∧ |u - v| ≤ δ) := by sorry

end OpenProblems.QEDM045Aux
