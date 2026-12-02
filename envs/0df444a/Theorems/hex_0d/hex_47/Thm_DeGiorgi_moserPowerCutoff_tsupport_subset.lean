-- Prove2me | Theorems.hex_0d.hex_47.Thm_DeGiorgi_moserPowerCutoff_tsupport_subset
-- name    : DeGiorgi.moserPowerCutoff_tsupport_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:02.685764+00:00
-- url     : https://prove2.me/theorems/0d47b327-a8d1-57ce-a2d7-7c4cc22eaf83
-- title:
--   De Giorgi: moser Power Cutoff tsupport subset
-- statement:
--   The De Giorgi construction uses the moser Power Cutoff tsupport subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L27-L32
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L27-L32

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

theorem DeGiorgi.moserPowerCutoff_tsupport_subset
    {u η : E → ℝ} {p s : ℝ}
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    tsupport (moserPowerCutoff (d := d) η u p) ⊆ Metric.ball (0 : E) s := by sorry
