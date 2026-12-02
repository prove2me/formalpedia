-- Prove2me | Theorems.hex_46.hex_6c.Thm_DeGiorgi_positivePartSub_sq_ge_gap_sq_of_lt
-- name    : DeGiorgi.positivePartSub_sq_ge_gap_sq_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:54.514635+00:00
-- url     : https://prove2.me/theorems/466c1d7b-d982-55dc-b820-0097f9686fbd
-- title:
--   De Giorgi: positive Part Sub sq ge gap sq of lt
-- statement:
--   The De Giorgi construction uses the positive Part Sub sq ge gap sq of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L27-L37
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L27-L37

import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi

theorem DeGiorgi.positivePartSub_sq_ge_gap_sq_of_lt
    {α : Type*} {u : α → ℝ} {θ lam : ℝ} {x : α}
    (hθl : θ < lam) (hxl : lam < u x) :
    (lam - θ) ^ 2 ≤ |positivePartSub u θ x| ^ 2 := by sorry
