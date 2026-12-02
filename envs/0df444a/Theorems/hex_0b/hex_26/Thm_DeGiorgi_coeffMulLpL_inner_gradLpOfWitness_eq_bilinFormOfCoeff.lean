-- Prove2me | Theorems.hex_0b.hex_26.Thm_DeGiorgi_coeffMulLpL_inner_gradLpOfWitness_eq_bilinFormOfCoeff
-- name    : DeGiorgi.coeffMulLpL_inner_gradLpOfWitness_eq_bilinFormOfCoeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:00:37.941048+00:00
-- url     : https://prove2.me/theorems/0b262b60-427d-5360-865b-81289718ee47
-- title:
--   De Giorgi: coeff Mul Lp L inner grad Lp Of Witness eq bilin Form Of Coeff
-- statement:
--   The De Giorgi construction uses the coeff Mul Lp L inner grad Lp Of Witness eq bilin Form Of Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/CoefficientOperator.lean#L359-L378
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/CoefficientOperator.lean#L359-L378

import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.coeffMulLpL_inner_gradLpOfWitness_eq_bilinFormOfCoeff
    {Ω : Set E} (A : EllipticCoeff d Ω)
    {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω) :
    ⟪coeffMulLpL A (gradLpOfWitness hu), gradLpOfWitness hv⟫_ℝ =
      bilinFormOfCoeff A hu hv := by sorry
