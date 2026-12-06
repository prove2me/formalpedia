-- Prove2me | solution 1 for GlobalTheory.T.isBoundedContinuousCuspidalAutomorphic_zero_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T23:25:08.976486+00:00
-- url     : https://prove2.me/submissions/95811034-3cb9-461b-8a49-8d80785086f4

import Mathlib
import Definitions.hex_52.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedContinuousCuspidalAutomorphicZeroAddSmu
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_f3.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedContinuousCuspidalAutomorphicZeroAddSmuStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_88.hex_e1.Thm_GlobalTheory_JSW_isBCC_zero_and_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), IsBCC (0 : GA E a → ℂ) ∧
    ∀ (c : ℂ) (F G : GA E a → ℂ), IsBCC F → IsBCC G → IsBCC (c • F + G) := by
  first | exact @GlobalTheory.JSW.isBCC_zero_and_add | exact GlobalTheory.JSW.isBCC_zero_and_add | (intros; apply GlobalTheory.JSW.isBCC_zero_and_add <;> assumption)
end _root_.GlobalTheory.T
