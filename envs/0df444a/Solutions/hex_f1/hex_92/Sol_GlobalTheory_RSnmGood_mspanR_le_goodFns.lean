-- Prove2me | solution 1 for GlobalTheory.RSnmGood.mspanR_le_goodFns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:51:38.746456+00:00
-- url     : https://prove2.me/submissions/10e4a8cb-b1f3-49bd-9e68-d63233e2b717

import Mathlib
import Definitions.hex_6f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsIntegralEntireTheta
import Definitions.hex_f3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormSmoothSpanNormLeShortRationalVector
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InverseTransposeMemCuspFormRapidKernelSpanContra
import Definitions.hex_77.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelOperatorIntegrableContinuousSmooth
import Definitions.hex_df.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodSmoothDecayModerateGrowthRightTranslate
import Definitions.hex_e1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsIntegralEntireGood
import Theorems.hex_a7.hex_bd.Thm_GlobalTheory_RSnmGood_mspanR_le_contGood
import Theorems.hex_ac.hex_ce.Thm_GlobalTheory_JSW_invT_mem_mspanR_contra
import Theorems.hex_ea.hex_31.Thm_GlobalTheory_MSpanDecay_Good_decays
import Theorems.hex_89.hex_59.Thm_GlobalTheory_MSpanDecay_mspanR_le_goodSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.RSnmGood
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.RSnmGood
theorem _root_.solution (ha : 0 < a) {π : CuspSub E a} (hπ : π.IsUnitary) :
    GlobalTheory.JSW.mspanR π ≤ GlobalTheory.RSnm.goodFns a := fun F hF =>
  ⟨(mspanR_le_contGood ha hπ hF).1, (mspanR_le_contGood ha hπ hF).2.decays,
    (GlobalTheory.MSpanDecay.mspanR_le_goodSub hπ.contra (GlobalTheory.JSW.invT_mem_mspanR_contra E a π F hF)).decays⟩
end GlobalTheory.RSnmGood
