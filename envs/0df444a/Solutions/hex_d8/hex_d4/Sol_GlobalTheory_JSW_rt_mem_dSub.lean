-- Prove2me | solution 1 for GlobalTheory.JSW.rt_mem_dSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:01:39.619764+00:00
-- url     : https://prove2.me/submissions/f4276811-9dea-4ff9-850e-d66456ec9aae

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmoothOfChartDerivativesAtIdentityStatement
import Definitions.hex_f3.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedContinuousCuspidalAutomorphicZeroAddSmuStatement
import Definitions.hex_9b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelOperatorIntegrableContinuousSmoothStatement
import Definitions.hex_8c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalArchimedeanKernelConvolutionOperatorStatement
import Definitions.hex_90.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficientStatement
import Definitions.hex_e3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFderivRealLieChartEqSumKernelOperatorsStatement
import Definitions.hex_d2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasFDerivAtRealLieChartKernelOperatorAtOneStatement
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Theorems.hex_a8.hex_a4.Thm_GlobalTheory_JSW_mspanR_rt
import Theorems.hex_b7.hex_27.Thm_GlobalTheory_JSW_word_rt
import Theorems.hex_62.hex_b5.Thm_GlobalTheory_JSW_mem_dSub
import Theorems.hex_07.hex_c4.Thm_GlobalTheory_JSW_isBCC_rt
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW
theorem _root_.solution {π : CuspSub E a} {φ : Sm E a} (hφ : φ ∈ dSub π) (h : GA E a) : rt E a h φ ∈ dSub π :=
  mem_dSub.2 fun l => by
    rw [word_rt]
    obtain ⟨h1, h2⟩ := mem_dSub.1 hφ (l.map (adH h))
    exact ⟨mspanR_rt h1 h, isBCC_rt h2 h⟩
end GlobalTheory.JSW
