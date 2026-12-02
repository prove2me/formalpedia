-- Prove2me | Theorems.hex_26.hex_ee.Thm_DeGiorgi_moser_fderiv_norm_zero_outside_tsupport
-- name    : DeGiorgi.moser_fderiv_norm_zero_outside_tsupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:13.181625+00:00
-- url     : https://prove2.me/theorems/26ee46a2-5730-5dc0-8a0e-9dc5144e1baa
-- title:
--   De Giorgi: moser fderiv norm zero outside tsupport
-- statement:
--   The De Giorgi construction uses the moser fderiv norm zero outside tsupport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L58-L67
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L58-L67

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moser_fderiv_norm_zero_outside_tsupport
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {x : E} (hx : x ∉ tsupport f) :
    ‖fderiv ℝ f x‖ = 0 := by sorry
