-- Prove2me | solution 1 for GlobalTheory.JSW.mspanR_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:08:56.981114+00:00
-- url     : https://prove2.me/submissions/86528da1-e105-4135-b069-20f610ba4812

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
import Theorems.hex_d8.hex_d4.Thm_GlobalTheory_JSW_rt_mem_dSub
import Theorems.hex_bf.hex_cb.Thm_GlobalTheory_JSW_mem_dSub_of_mem
import Theorems.hex_37.hex_a6.Thm_GlobalTheory_JSW_kerOp_mem_dSub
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
theorem _root_.solution (hB : GlobalTheory.Published.CuspFormsBoundedGL) {π : CuspSub E a} (hπ : π.IsUnitary) :
    mspanR π ≤ (dSub π).map (Sm E a).subtype := by
  refine sInf_le ⟨fun φ hφ => ⟨φ, mem_dSub_of_mem hB hπ hφ, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩ h
    exact ⟨rt E a h φ, rt_mem_dSub hφ h, rfl⟩
  · rintro _ ⟨φ, hφ, rfl⟩ X _ ν _ k γ hk
    obtain ⟨ψ, h1, h2⟩ := kerOp_mem_dSub hφ ν k γ hk
    exact ⟨ψ, h1, h2⟩
end GlobalTheory.JSW
