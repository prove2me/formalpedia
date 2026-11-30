-- Prove2me | solution 1 for GlobalTheory.T.padicInt_exists_level_not_dvd_mul_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:42:55.18142+00:00
-- url     : https://prove2.me/submissions/67bf4bf9-eabc-4b5f-ab16-ee8746df6085

import Mathlib
import Definitions.hex_35.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntExistsLevelNotDvdMulLift
import Mathlib
import Definitions.hex_0f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntExistsLevelNotDvdMulLiftStatement
import Theorems.hex_f4.hex_b0.Thm_GlobalTheory_padicInt_toZModPow_not_dvd_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (c : ℤ_[l]), c ≠ 0 → ∀ e : ℕ, 0 < e → ∃ N : ℕ, ∀ m : ℤ, PadicInt.toZModPow N c = (m : ZMod (l ^ N)) → ¬ ((l : ℤ) ^ N ∣ e * m) := by
  first | exact @GlobalTheory.padicInt_toZModPow_not_dvd_mul | exact GlobalTheory.padicInt_toZModPow_not_dvd_mul | (intros; apply GlobalTheory.padicInt_toZModPow_not_dvd_mul <;> assumption)
end _root_.GlobalTheory.T
