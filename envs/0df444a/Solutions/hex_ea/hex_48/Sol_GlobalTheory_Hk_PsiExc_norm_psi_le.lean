-- Prove2me | solution 1 for GlobalTheory.Hk.PsiExc.norm_psi_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:29:40.494079+00:00
-- url     : https://prove2.me/submissions/99868a03-5153-433b-bdbb-ceb873e219f4

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AnalyticAtDslope
import Definitions.hex_ee.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionFamilyContinuationGrowth
import Definitions.hex_75.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyLogDerivReGtOne
import Definitions.hex_02.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogDerivSubExceptionalLe
import Definitions.hex_62.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TruncatedPerronOfLeTwoVonMangoldt
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumVonMangoldtLeTwoMul
import Definitions.hex_46.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZero
import Theorems.hex_55.hex_bd.Thm_GlobalTheory_Hk_PsiExc_norm_lamChi_le
import Theorems.hex_75.hex_69.Thm_GlobalTheory_Hk_LogDerivHalf_norm_lamChi_le
import Theorems.hex_1c.hex_43.Thm_GlobalTheory_Hk_LogDeriv_norm_lamChi_le
import Theorems.hex_87.hex_ab.Thm_GlobalTheory_Mem_An_sum_vonMangoldt_le_two_mul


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
theorem _root_.solution (𝓕 : LFam) (χ : AddChar 𝓕.G ℂ) {u : ℝ} (hu : 0 ≤ u) : ‖𝓕.psi χ u‖ ≤ 4 * u := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => norm_lamChi_le 𝓕 χ n).trans ?_)
  rw [← Finset.mul_sum]
  have := GlobalTheory.Mem.An.sum_vonMangoldt_le_two_mul u hu
  linarith
end GlobalTheory.Hk.PsiExc
