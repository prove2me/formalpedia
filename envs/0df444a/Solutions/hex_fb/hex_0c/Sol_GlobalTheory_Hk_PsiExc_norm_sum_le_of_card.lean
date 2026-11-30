-- Prove2me | solution 1 for GlobalTheory.Hk.PsiExc.norm_sum_le_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:54:59.175049+00:00
-- url     : https://prove2.me/submissions/c2d7c8f9-ff60-4ecb-a2cc-305cacd5f0a9

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AnalyticAtDslope
import Definitions.hex_ee.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionFamilyContinuationGrowth
import Definitions.hex_75.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyLogDerivReGtOne
import Definitions.hex_02.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogDerivSubExceptionalLe
import Definitions.hex_62.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TruncatedPerronOfLeTwoVonMangoldt
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumVonMangoldtLeTwoMul
import Definitions.hex_46.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.PsiExc
namespace GlobalTheory.Hk.PsiExc
theorem _root_.solution {Z : Finset ℝ} (hZ : Z.card ≤ 1) {f : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ β ∈ Z, ‖f β‖ ≤ b) : ‖∑ β ∈ Z, f β‖ ≤ b := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ b h).trans ?_)
  have : (Z.card : ℝ) ≤ 1 := by exact_mod_cast hZ
  rw [nsmul_eq_mul]
  nlinarith
end GlobalTheory.Hk.PsiExc
