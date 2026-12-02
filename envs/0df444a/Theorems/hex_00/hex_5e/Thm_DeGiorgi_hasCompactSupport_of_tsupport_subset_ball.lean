-- Prove2me | Theorems.hex_00.hex_5e.Thm_DeGiorgi_hasCompactSupport_of_tsupport_subset_ball
-- name    : DeGiorgi.hasCompactSupport_of_tsupport_subset_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:13:49.934049+00:00
-- url     : https://prove2.me/theorems/005e3b31-0e7a-5443-9af8-9a29f95a7382
-- title:
--   De Giorgi: has Compact Support of tsupport subset ball
-- statement:
--   The De Giorgi construction uses the has Compact Support of tsupport subset ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L58-L66
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L58-L66

import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.hasCompactSupport_of_tsupport_subset_ball
    {f : E → ℝ} {x₀ : E} {s : ℝ}
    (hsub : tsupport f ⊆ Metric.ball x₀ s) :
    HasCompactSupport f := by sorry
