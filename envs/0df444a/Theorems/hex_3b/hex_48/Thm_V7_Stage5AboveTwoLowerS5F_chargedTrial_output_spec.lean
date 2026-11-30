-- Prove2me | Theorems.hex_3b.hex_48.Thm_V7_Stage5AboveTwoLowerS5F_chargedTrial_output_spec
-- name    : V7.Stage5AboveTwoLowerS5F.chargedTrial_output_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:17:35.629089+00:00
-- url     : https://prove2.me/theorems/3b484edd-445e-56d1-ab2b-957a8f3c1002
-- title:
--   Stage5 Above Two Lower S5 F: charged Trial output spec
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the charged Trial output spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/LocalTrialAdapter.lean#L119-L131
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/LocalTrialAdapter.lean#L119-L131

import Definitions.hex_3d.hex_99.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LowerTheorem
import Definitions.hex_1b.hex_b8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LocalTrialAdapter
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F

theorem V7.Stage5AboveTwoLowerS5F.chargedTrial_output_spec (trial : LocalTrial d) (M D : ℝ) {eps : ℝ}
    (x0 : Point d) (history : List (Observation d))
    (hex : ∃ obs ∈ history, lpNorm (conjugateExponent p) obs.gradient ≤ eps) :
    ∃ obs ∈ history,
      (chargedTrialAlgorithm p trial M D eps).output x0 history = obs.point ∧
      lpNorm (conjugateExponent p) obs.gradient ≤ eps := by sorry
