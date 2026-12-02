-- Prove2me | Theorems.hex_1f.hex_e6.Thm_DeGiorgi_affine_scale_measure_ne_zero
-- name    : DeGiorgi.affine_scale_measure_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:49.304582+00:00
-- url     : https://prove2.me/theorems/1fe6fbd5-fd53-50dd-82d1-726b94355a7f
-- title:
--   De Giorgi: affine scale measure ne zero
-- statement:
--   The De Giorgi construction uses the affine scale measure ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L377-L385
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L377-L385

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.affine_scale_measure_ne_zero
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) ≠ 0 := by sorry
