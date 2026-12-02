-- Prove2me | Theorems.hex_46.hex_7f.Thm_DeGiorgi_abs_fderiv_apply_le_norm_fderiv
-- name    : DeGiorgi.abs_fderiv_apply_le_norm_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:12:28.699599+00:00
-- url     : https://prove2.me/theorems/467fd37d-2f4e-5ac6-bacc-de98f6f23bf9
-- title:
--   De Giorgi: abs fderiv apply le norm fderiv
-- statement:
--   The De Giorgi construction uses the abs fderiv apply le norm fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L194-L209
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L194-L209

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
omit [NeZero d]

theorem DeGiorgi.abs_fderiv_apply_le_norm_fderiv
    {f : E → ℝ} {x : E} (i : Fin d) :
    |(fderiv ℝ f x) (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ f x‖ := by sorry
