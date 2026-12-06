-- Prove2me | solution 1 for GlobalTheory.T.encard_seminormBall_mul_le_convexity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:47:09.999092+00:00
-- url     : https://prove2.me/submissions/82ed9101-b45e-4b3a-8705-017ed7a0daea

import Mathlib
import Definitions.hex_1a.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallMulLeConvexity
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_61.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallMulLeConvexityStatement
import Theorems.hex_57.hex_8a.Thm_GlobalTheory_VolBr_isBallFam_encard_mul_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.VolBr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [AddCommGroup G] (Λ : AddSubgroup G) (B : ℝ → Set G), IsBallFam Λ B → ∀ n : ℕ, 0 < n → (B n).Finite → (B n).encard * (B (n / 2)).encard ≤ (B 1).encard * (B (n ^ 2 + n / 2)).encard := by
  first | exact @GlobalTheory.VolBr.isBallFam_encard_mul_le | exact GlobalTheory.VolBr.isBallFam_encard_mul_le | (intros; apply GlobalTheory.VolBr.isBallFam_encard_mul_le <;> assumption)
end _root_.GlobalTheory.T
