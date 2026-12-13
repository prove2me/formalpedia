-- Prove2me | solution 1 for VerticalOwnership.CheapTalk.eq_E_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T04:07:21.543091+00:00
-- url     : https://prove2.me/submissions/66bf8b11-b17c-4c0d-b0ba-76a6e355ddc8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_9b.hex_43.Def_VerticalOwnership_CheapTalk_Setting
import Theorems.hex_36.hex_15.Thm_VerticalOwnership_CheapTalk_eq_E_1_numerator_pos
import Theorems.hex_64.hex_00.Thm_VerticalOwnership_CheapTalk_eq_E_1_denominator_pos

open MeasureTheory ProbabilityTheory Filter Topology
open VerticalOwnership.CheapTalk

theorem solution (M : Model) (hM : M.Standing) :
    0 < M.πr M.μL 0 M.KH - M.πr M.μL 0 M.KL ∧
    0 < M.πs M.μL 0 M.KL - M.πs M.μL 0 M.KH ∧
    ∀ β ∈ Set.Icc (0 : ℝ) 1, (M.cond13 β ↔ M.betaCT ≤ β) := by
  have h1 := eq_E_1_numerator_pos M hM
  have h2 := eq_E_1_denominator_pos M hM
  refine ⟨h1, h2, fun β _ => ?_⟩
  unfold Model.cond13 Model.betaCT Model.vr
  rw [div_le_iff₀ h2]
  constructor <;> intro h <;> linarith
