-- Prove2me | solution 1 for GlobalTheory.FockSeq.isFockIsometry_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:25:01.046389+00:00
-- url     : https://prove2.me/submissions/6a22de30-de03-4147-84d8-0e6f948da320

import Mathlib
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Theorems.hex_8c.hex_48.Thm_GlobalTheory_FockSeq_mfact_cast
import Theorems.hex_bd.hex_d8.Thm_GlobalTheory_FockSeq_star_wt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockSeq
open MvPolynomial GlobalTheory.FockAlg
variable {σ : Type}
variable [DecidableEq σ]
namespace GlobalTheory.FockSeq
theorem _root_.solution : IsFockIP (emb σ) := by
  intro α β
  rw [emb_monomial, emb_monomial, lp.inner_single_left, lp.single_apply, one_mul, one_mul]
  by_cases h : α = β
  · subst h
    rw [Pi.single_eq_same, if_pos rfl, RCLike.inner_apply, mul_comm, star_wt_mul, mfact_cast]
  · rw [Pi.single_eq_of_ne h, if_neg h, inner_zero_right]
end GlobalTheory.FockSeq
