-- Prove2me | Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
-- name    : DeGiorgi.matMulE_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:36:46.398813+00:00
-- url     : https://prove2.me/theorems/17785257-6679-5cf9-b3e8-deb147c1b6c1
-- title:
--   De Giorgi: mat Mul E apply
-- statement:
--   The De Giorgi construction uses the mat Mul E apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L32-L35
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L32-L35

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi

theorem DeGiorgi.matMulE_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (ξ : AmbientSpace d) (i : Fin d) :
    matMulE M ξ i = Matrix.mulVec M ξ.ofLp i := by sorry

attribute [defeq] DeGiorgi.matMulE_apply
