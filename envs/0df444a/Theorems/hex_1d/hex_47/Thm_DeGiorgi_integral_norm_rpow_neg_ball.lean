-- Prove2me | Theorems.hex_1d.hex_47.Thm_DeGiorgi_integral_norm_rpow_neg_ball
-- name    : DeGiorgi.integral_norm_rpow_neg_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:42:01.84654+00:00
-- url     : https://prove2.me/theorems/1d47dbba-7da3-50a4-9cfa-27905ca2b064
-- title:
--   De Giorgi: integral norm rpow neg ball
-- statement:
--   The De Giorgi construction uses the integral norm rpow neg ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L750-L794
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L750-L794

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.integral_norm_rpow_neg_ball {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ (1 - (d : ℝ)) ∂volume =
    ↑d * (volume (Metric.ball (0 : E) 1)).toReal * R := by sorry
