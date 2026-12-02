-- Prove2me | Theorems.hex_41.hex_c8.Thm_DeGiorgi_abs_det_fderiv_inversion_zero_one
-- name    : DeGiorgi.abs_det_fderiv_inversion_zero_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:03:14.92602+00:00
-- url     : https://prove2.me/theorems/41c80761-a373-5547-90c8-c616ef2f7e90
-- title:
--   De Giorgi: abs det fderiv inversion zero one
-- statement:
--   The De Giorgi construction uses the abs det fderiv inversion zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L185-L189
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L185-L189

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.abs_det_fderiv_inversion_zero_one {x : E} (hx : x ≠ (0 : E)) :
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det| =
      ((1 / ‖x‖) ^ 2) ^ d := by sorry
