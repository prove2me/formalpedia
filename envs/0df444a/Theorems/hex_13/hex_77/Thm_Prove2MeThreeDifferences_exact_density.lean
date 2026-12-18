-- Prove2me | Theorems.hex_13.hex_77.Thm_Prove2MeThreeDifferences_exact_density
-- name    : Prove2MeThreeDifferences.exact_density
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:40:54.092483+00:00
-- url     : https://prove2.me/theorems/13774713-c610-5be0-abe9-180b96d8c1e8
-- title:
--   Exact all-triple density and pair-sum periodic attainment
-- statement:
--   For each triple of distinct positive integers, the supremum of upper densities of sets of integers avoiding those differences equals the maximum over circle parameters of the minimum distance of any of the three multiples to an integer. A periodic avoiding set attains that density with period the sum of two different entries. [Original source](https://arxiv.org/pdf/1611.03940) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/haralambis-three-differences/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/haralambis-three-differences/LEAN.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/HaralambisTheorem.lean)
-- source:
--   Haralambis (1977); Liu and Robinson, Conjecture 3, §6 of arXiv:1611.03940, https://arxiv.org/pdf/1611.03940

import Definitions.hex_13.hex_c0.Def_Prove2MeThreeDifferences

open Prove2MeThreeDifferences

open scoped BigOperators

theorem Prove2MeThreeDifferences.exact_density (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (hdist : Function.Injective d) :
    packingDensity d = circleValue d ∧
    ∃ (i j : Fin 3) (_ : i ≠ j) (A : Set ℤ),
      Avoids d A ∧
      (∀ x : ℤ, x ∈ A ↔ x + (d i : ℤ) + (d j : ℤ) ∈ A) ∧
      upperDensity A = packingDensity d := by sorry
