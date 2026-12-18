-- Prove2me | Theorems.hex_12.hex_ca.Thm_CalibMechDesign_quotaOverflowBound
-- name    : CalibMechDesign.quotaOverflowBound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:14:33.272662+00:00
-- url     : https://prove2.me/theorems/12ca5da2-492f-5ed0-8470-45dd598c40e1
-- title:
--   Probability of exhausting a report quota before the end of a block
-- statement:
--   For a finite type law $f$ there is a constant $C_f\ge 0$ such that for $m<n$ independent draws, writing $N_j$ for the number of draws of type $j$,
--   $$\Pr\{\exists j:\ N_j>nf(j)\}\le\frac{mC_f}{(n-m)^2}.$$
--   This controls the fraction of rounds in which an honest report can require adjustment in the block mechanism, including distributions with zero-probability types.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.2, Proposition C.1, proof following (C.46)–(C.47), pp. 57–58. Finite-sample frequency estimate for the fractional quota implementation.

import Mathlib
open Finset

theorem CalibMechDesign.quotaOverflowBound {X : Type*} [Fintype X] [DecidableEq X] (f : X → ℝ) (hf : f ∈ stdSimplex ℝ X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ), m < n →
      (∑ h : Fin m → X, (∏ i, f (h i)) *
        (if ∃ j, (n:ℝ)*f j < ∑ i, (if h i = j then (1:ℝ) else 0) then 1 else 0)) ≤
        (m:ℝ)*C/((n:ℝ)-m)^2 := by sorry
