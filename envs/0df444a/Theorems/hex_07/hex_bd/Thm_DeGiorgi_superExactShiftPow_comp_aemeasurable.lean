-- Prove2me | Theorems.hex_07.hex_bd.Thm_DeGiorgi_superExactShiftPow_comp_aemeasurable
-- name    : DeGiorgi.superExactShiftPow_comp_aemeasurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:06:15.115791+00:00
-- url     : https://prove2.me/theorems/07bd7054-a4f3-524f-9aa6-0132fbd81340
-- title:
--   De Giorgi: super Exact Shift Pow comp aemeasurable
-- statement:
--   The De Giorgi construction uses the super Exact Shift Pow comp aemeasurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1386-L1392
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1386-L1392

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

theorem DeGiorgi.superExactShiftPow_comp_aemeasurable
    {Ω : Set E} {u : E → ℝ} {ε a : ℝ}
    (hε : 0 < ε) (hu : MemW1pWitness 2 u Ω) :
    AEMeasurable (fun x => superExactShiftPow ε a (u x)) (volume.restrict Ω) := by sorry
