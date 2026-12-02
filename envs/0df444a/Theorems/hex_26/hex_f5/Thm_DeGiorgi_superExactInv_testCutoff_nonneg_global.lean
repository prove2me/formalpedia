-- Prove2me | Theorems.hex_26.hex_f5.Thm_DeGiorgi_superExactInv_testCutoff_nonneg_global
-- name    : DeGiorgi.superExactInv_testCutoff_nonneg_global
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:08:54.071432+00:00
-- url     : https://prove2.me/theorems/26f53d74-dea0-5be0-9c5e-ecdcf9d2da30
-- title:
--   De Giorgi: super Exact Inv test Cutoff nonneg global
-- statement:
--   The De Giorgi construction uses the super Exact Inv test Cutoff nonneg global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L980-L1000
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L980-L1000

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

theorem DeGiorgi.superExactInv_testCutoff_nonneg_global
    {u η : E → ℝ} {ε p s : ℝ}
    (hε : 0 < ε) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∀ x, 0 ≤ superExactTestCutoff η u ε (-(1 + p)) x := by sorry
