-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_denom_ne_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:27:41.543486+00:00
-- url     : https://prove2.me/submissions/ed49c5ef-f815-4fd5-a137-738a36377ad6

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_38.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GJFERat
import Theorems.hex_dd.hex_36.Thm_GroundTheory_Automorphic_GodementJacquet_exists_eval_ne_zero
import Theorems.hex_6a.hex_54.Thm_GroundTheory_Automorphic_GodementJacquet_exists_re_of_norm_qs_lt
import Theorems.hex_11.hex_78.Thm_GroundTheory_Automorphic_GodementJacquet_qs_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (R : RatFunc ℂ) :
    ∃ s₁ : ℝ, ∀ s : ℂ, s₁ < s.re → R.denom.eval (qs F s) ≠ 0 := by
  obtain ⟨ε, hε, h⟩ := exists_eval_ne_zero R.denom_ne_zero
  obtain ⟨s₁, hs₁⟩ := exists_re_of_norm_qs_lt (F := F) hε
  exact ⟨s₁, fun s hs => h _ (qs_ne_zero s) (hs₁ s hs)⟩
end GroundTheory.Automorphic.GodementJacquet
