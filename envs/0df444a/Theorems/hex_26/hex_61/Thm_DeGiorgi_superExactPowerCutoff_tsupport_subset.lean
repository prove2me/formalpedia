-- Prove2me | Theorems.hex_26.hex_61.Thm_DeGiorgi_superExactPowerCutoff_tsupport_subset
-- name    : DeGiorgi.superExactPowerCutoff_tsupport_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:06:35.964163+00:00
-- url     : https://prove2.me/theorems/2661db11-dbd7-5410-bfa8-421059b7308f
-- title:
--   De Giorgi: super Exact Power Cutoff tsupport subset
-- statement:
--   The De Giorgi construction uses the super Exact Power Cutoff tsupport subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L857-L868
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L857-L868

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
omit [NeZero d]

theorem DeGiorgi.superExactPowerCutoff_tsupport_subset
    {u η : E → ℝ} {ε a s : ℝ}
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    tsupport (superExactPowerCutoff η u ε a) ⊆ Metric.ball (0 : E) s := by sorry
