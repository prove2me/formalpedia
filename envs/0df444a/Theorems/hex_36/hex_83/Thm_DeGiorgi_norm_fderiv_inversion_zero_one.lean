-- Prove2me | Theorems.hex_36.hex_83.Thm_DeGiorgi_norm_fderiv_inversion_zero_one
-- name    : DeGiorgi.norm_fderiv_inversion_zero_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:03:16.337662+00:00
-- url     : https://prove2.me/theorems/368325c0-5510-5c35-9cd7-b35942e94f1d
-- title:
--   De Giorgi: norm fderiv inversion zero one
-- statement:
--   The De Giorgi construction uses the norm fderiv inversion zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L281-L305
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L281-L305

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

theorem DeGiorgi.norm_fderiv_inversion_zero_one {x : E} (hx : x ≠ (0 : E)) :
    ‖fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x‖ ≤ (1 / ‖x‖) ^ 2 := by sorry
