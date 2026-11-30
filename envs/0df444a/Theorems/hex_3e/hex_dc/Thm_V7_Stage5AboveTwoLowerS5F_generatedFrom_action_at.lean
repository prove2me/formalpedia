-- Prove2me | Theorems.hex_3e.hex_dc.Thm_V7_Stage5AboveTwoLowerS5F_generatedFrom_action_at
-- name    : V7.Stage5AboveTwoLowerS5F.generatedFrom_action_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:17:09.170335+00:00
-- url     : https://prove2.me/theorems/3edc2067-9382-50b5-83b5-3fb0c7dab808
-- title:
--   Stage5 Above Two Lower S5 F: generated From action at
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the generated From action at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/LocalTrialAdapter.lean#L73-L100
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/LocalTrialAdapter.lean#L73-L100

import Definitions.hex_3d.hex_99.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LowerTheorem
import Definitions.hex_1b.hex_b8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LocalTrialAdapter
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F

theorem V7.Stage5AboveTwoLowerS5F.generatedFrom_action_at (trial : LocalTrial d) {state : trial.State}
    {trace : List (Observation d)} (fallback : Point d)
    (hgen : TrialGeneratedFrom trial state trace)
    {k : ℕ} (hk : k < trace.length) :
    trialActionPoint trial (replayTrial trial state (trace.take k)) fallback =
      (trace.get ⟨k, hk⟩).point := by sorry
