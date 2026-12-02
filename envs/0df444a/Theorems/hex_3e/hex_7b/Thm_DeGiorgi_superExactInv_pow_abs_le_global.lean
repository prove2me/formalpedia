-- Prove2me | Theorems.hex_3e.hex_7b.Thm_DeGiorgi_superExactInv_pow_abs_le_global
-- name    : DeGiorgi.superExactInv_pow_abs_le_global
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:07:48.551946+00:00
-- url     : https://prove2.me/theorems/3e7b4f84-cad9-57de-9804-b4b516ce7e79
-- title:
--   De Giorgi: super Exact Inv pow abs le global
-- statement:
--   The De Giorgi construction uses the super Exact Inv pow abs le global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1372-L1383
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1372-L1383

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

theorem DeGiorgi.superExactInv_pow_abs_le_global
    {ε p t : ℝ} (hε : 0 < ε) (hp : 0 ≤ p) :
    |superExactShiftPow ε (-p) t| ≤ (ε / 2) ^ (-p) := by sorry
