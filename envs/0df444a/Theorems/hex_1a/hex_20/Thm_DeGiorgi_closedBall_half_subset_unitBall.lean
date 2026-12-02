-- Prove2me | Theorems.hex_1a.hex_20.Thm_DeGiorgi_closedBall_half_subset_unitBall
-- name    : DeGiorgi.closedBall_half_subset_unitBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:51:53.553171+00:00
-- url     : https://prove2.me/theorems/1a209a6b-5f54-5bef-853c-b1f415c92f8f
-- title:
--   De Giorgi: closed Ball half subset unit Ball
-- statement:
--   The De Giorgi construction uses the closed Ball half subset unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L156-L166
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L156-L166

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]

theorem DeGiorgi.closedBall_half_subset_unitBall
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ)) :
    Metric.closedBall x (1 / 2 : ℝ) ⊆ Metric.ball (0 : E) 1 := by sorry
