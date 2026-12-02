-- Prove2me | Theorems.hex_47.hex_47.Thm_DeGiorgi_super_fderiv_norm_zero_outside_tsupport
-- name    : DeGiorgi.super_fderiv_norm_zero_outside_tsupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:08:09.956412+00:00
-- url     : https://prove2.me/theorems/4747c876-423f-5f96-ae7b-bf44e1e131e9
-- title:
--   De Giorgi: super fderiv norm zero outside tsupport
-- statement:
--   The De Giorgi construction uses the super fderiv norm zero outside tsupport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L126-L135
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L126-L135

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

theorem DeGiorgi.super_fderiv_norm_zero_outside_tsupport
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {x : E} (hx : x ∉ tsupport f) :
    ‖fderiv ℝ f x‖ = 0 := by sorry
