-- Prove2me | Theorems.hex_17.hex_72.Thm_DeGiorgi_superExactTestCutoff_tsupport_subset
-- name    : DeGiorgi.superExactTestCutoff_tsupport_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:06:16.874651+00:00
-- url     : https://prove2.me/theorems/1772bbee-4657-5e0f-b6e1-69d031715198
-- title:
--   De Giorgi: super Exact Test Cutoff tsupport subset
-- statement:
--   The De Giorgi construction uses the super Exact Test Cutoff tsupport subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L871-L880
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L871-L880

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

theorem DeGiorgi.superExactTestCutoff_tsupport_subset
    {u η : E → ℝ} {ε a s : ℝ}
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    tsupport (superExactTestCutoff η u ε a) ⊆ Metric.ball (0 : E) s := by sorry
