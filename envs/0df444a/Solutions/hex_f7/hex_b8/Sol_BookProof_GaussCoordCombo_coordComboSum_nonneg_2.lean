-- Prove2me | solution 2 for BookProof.GaussCoordCombo.coordComboSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:00:21.011698+00:00
-- url     : https://prove2.me/submissions/1341abe6-4e71-418d-ab54-e7b7db1eda37

-- Generated from ChapterGaussCoordCombo.lean — theorem BookProof.GaussCoordCombo.coordComboSum_nonneg
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Mathlib
import Definitions.hex_b7.hex_ab.Def_ChapterGaussCoordCombo
open BookProof.GaussCoordCombo



open MvPolynomial BookProof.HermiteProductCore

noncomputable section

variable {d : ℕ}
theorem solution (c : ℕ → ℝ) (p K : ℕ) : 0 ≤ coordComboSum c p K := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
