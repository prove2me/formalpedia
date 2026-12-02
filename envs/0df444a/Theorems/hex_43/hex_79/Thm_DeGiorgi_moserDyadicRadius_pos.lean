-- Prove2me | Theorems.hex_43.hex_79.Thm_DeGiorgi_moserDyadicRadius_pos
-- name    : DeGiorgi.moserDyadicRadius_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:34.94008+00:00
-- url     : https://prove2.me/theorems/43799bfb-85b9-5ae1-9fec-515603062a43
-- title:
--   De Giorgi: moser Dyadic Radius pos
-- statement:
--   The De Giorgi construction uses the moser Dyadic Radius pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L59-L62
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L59-L62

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

theorem DeGiorgi.moserDyadicRadius_pos (n : ℕ) :
    0 < moserDyadicRadius n := by sorry
