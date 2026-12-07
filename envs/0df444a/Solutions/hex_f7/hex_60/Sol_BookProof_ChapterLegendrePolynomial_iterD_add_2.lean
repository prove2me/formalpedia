-- Prove2me | solution 2 for BookProof.ChapterLegendrePolynomial.iterD_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:52:23.70981+00:00
-- url     : https://prove2.me/submissions/89ed9740-39ae-4ec2-8b77-dea938faa747

-- Generated from ChapterLegendrePolynomial.lean — theorem BookProof.ChapterLegendrePolynomial.iterD_add
import Mathlib
import Definitions.hex_43.hex_db.Def_ChapterLegendrePolynomial
open BookProof.ChapterLegendrePolynomial



open Polynomial
theorem solution (k : ℕ) (p q : ℝ[X]) :
    derivative^[k] (p + q) = derivative^[k] p + derivative^[k] q := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
