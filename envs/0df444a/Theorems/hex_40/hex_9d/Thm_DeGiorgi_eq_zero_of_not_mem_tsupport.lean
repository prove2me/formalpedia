-- Prove2me | Theorems.hex_40.hex_9d.Thm_DeGiorgi_eq_zero_of_not_mem_tsupport
-- name    : DeGiorgi.eq_zero_of_not_mem_tsupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:14:00.864456+00:00
-- url     : https://prove2.me/theorems/409d7091-bfa8-5b01-ba5d-b77f9afdaab0
-- title:
--   De Giorgi: eq zero of not mem tsupport
-- statement:
--   The De Giorgi construction uses the eq zero of not mem tsupport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L52-L55
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L52-L55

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

theorem DeGiorgi.eq_zero_of_not_mem_tsupport
    {f : E → ℝ} {x : E} (hx : x ∉ tsupport f) : f x = 0 := by sorry
