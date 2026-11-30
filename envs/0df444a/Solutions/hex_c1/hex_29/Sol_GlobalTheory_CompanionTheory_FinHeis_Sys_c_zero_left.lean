-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinHeis.Sys.c_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T17:34:13.683415+00:00
-- url     : https://prove2.me/submissions/88f647d5-714e-44aa-99ac-2853e6acaa41

import Mathlib
import Definitions.hex_ce.hex_81.Def_Development_AutomorphicSpectrum_Definitions_MembershipCriteria_LaEqSqrtSmulLam
import Theorems.hex_b6.hex_91.Thm_GlobalTheory_CompanionTheory_FinHeis_Sys_c_mul_c_swap
import Theorems.hex_56.hex_4a.Thm_GlobalTheory_CompanionTheory_FinHeis_Sys_c_zero_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinHeis
variable {X M : Type} [AddCommGroup X] [AddCommGroup M] [Module ℂ M] (S : Sys X M)
open GlobalTheory.CompanionTheory.FinHeis.Sys
namespace GlobalTheory.CompanionTheory.FinHeis.Sys
theorem _root_.solution (x : X) : S.c 0 x = 1 := by
  have h := S.c_mul_c_swap x 0
  rwa [S.c_zero_right, one_mul] at h
end GlobalTheory.CompanionTheory.FinHeis.Sys
