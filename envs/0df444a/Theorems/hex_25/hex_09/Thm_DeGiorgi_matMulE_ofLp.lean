-- Prove2me | Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
-- name    : DeGiorgi.matMulE_ofLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:36:47.262226+00:00
-- url     : https://prove2.me/theorems/2509a12b-c29d-525f-9aa1-383397f46b39
-- title:
--   De Giorgi: mat Mul E of Lp
-- statement:
--   The De Giorgi construction uses the mat Mul E of Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L28-L30
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L28-L30

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi

theorem DeGiorgi.matMulE_ofLp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (ξ : AmbientSpace d) :
    (matMulE M ξ).ofLp = Matrix.mulVec M ξ.ofLp := by sorry

attribute [defeq] DeGiorgi.matMulE_ofLp
