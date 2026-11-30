-- Prove2me | solution 1 for GlobalTheory.T.sum_padicValNat_log_eq_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:20:55.495436+00:00
-- url     : https://prove2.me/submissions/61cd4d02-6f43-4b5b-ba99-adf40e1c7a2b

import Mathlib
import Definitions.hex_19.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatLogEqLog
import Mathlib
import Definitions.hex_ad.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatLogEqLogStatement
import Theorems.hex_11.hex_6b.Thm_GlobalTheory_finsum_padicValNat_mul_log_eq_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ m : ℕ, m ≠ 0 → (Function.support fun p : ℕ => if p.Prime then (padicValNat p m : ℝ) * Real.log p else 0).Finite ∧ ∑ᶠ p : ℕ, (if p.Prime then (padicValNat p m : ℝ) * Real.log p else 0) = Real.log m := by
  first | exact @GlobalTheory.finsum_padicValNat_mul_log_eq_log | exact GlobalTheory.finsum_padicValNat_mul_log_eq_log | (intros; apply GlobalTheory.finsum_padicValNat_mul_log_eq_log <;> assumption)
end _root_.GlobalTheory.T
