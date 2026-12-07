-- Prove2me | solution 2 for BookProof.YangMillsHermite.starP_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:05:04.762864+00:00
-- url     : https://prove2.me/submissions/074b0453-486a-4000-9241-46084ae5b9c6

-- Generated from ChapterYangMillsHermite.lean — theorem BookProof.YangMillsHermite.starP_mul
import Mathlib
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.YangMillsHermite







open MeasureTheory Complex MvPolynomial
open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.FriedrichsExtension BookProof.HashimotoShiftInvert

noncomputable section

variable {d : ℕ}
theorem solution (p q : MvPolynomial (Fin d) ℂ) :
    starP (p * q) = starP p * starP q := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
