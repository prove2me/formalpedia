-- Prove2me | solution 1 for GlobalTheory.T.exists_log_ncard_seminormBall_exp_small_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:58:14.900335+00:00
-- url     : https://prove2.me/submissions/2456a073-3279-4d66-83c9-85707d50c58a

import Mathlib
import Definitions.hex_11.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogNcardSeminormBallExpSmallLe
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_94.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogNcardSeminormBallExpSmallLeStatement
import Theorems.hex_ec.hex_b8.Thm_GlobalTheory_VolBr_log_ncard_ball_exp_le
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution : ∀ (G : Type) [AddCommGroup G] (Λ : ℕ → AddSubgroup G) (B : ℕ → ℝ → Set G) (d : ℕ), 0 < d → (∀ m, IsBallFam (Λ m) (B m)) → (∀ m R, (B m R).Finite) → ∀ C : ℝ, (∀ᶠ m : ℕ in atTop, Real.log ((B m (Real.exp (3 * m))).ncard : ℝ) ≤ C * (m : ℝ) ^ d) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, Real.log ((B m (Real.exp (δ * m))).ncard : ℝ) ≤ Real.log ((B m 1).ncard : ℝ) + ε * (m : ℝ) ^ d := by
  first | exact @GlobalTheory.VolBr.log_ncard_ball_exp_le | exact GlobalTheory.VolBr.log_ncard_ball_exp_le | (intros; apply GlobalTheory.VolBr.log_ncard_ball_exp_le <;> assumption)
end _root_.GlobalTheory.T
