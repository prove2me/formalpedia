-- Prove2me | Theorems.hex_0e.hex_54.Thm_DeGiorgi_riesz_kernel_integrable
-- name    : DeGiorgi.riesz_kernel_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:41:42.776999+00:00
-- url     : https://prove2.me/theorems/0e54d856-250b-5e56-b2db-e78f60e847a1
-- title:
--   De Giorgi: riesz kernel integrable
-- statement:
--   The De Giorgi construction uses the riesz kernel integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L796-L828
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L796-L828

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

theorem DeGiorgi.riesz_kernel_integrable
    {R : ℝ} (_hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ (1 - (d : ℝ)))
      (Metric.ball (0 : E) R) volume := by sorry
