-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.thZero_coefIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:23:03.242964+00:00
-- url     : https://prove2.me/submissions/ca8f3cee-52a6-465c-8c26-a5b075416cb8

import Mathlib
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Theorems.hex_ca.hex_50.Thm_Formalism_L2_KerInert_AlgP_thMM_analytic
import Theorems.hex_97.hex_92.Thm_Formalism_L2_KerInert_AlgP_taylor_mem_of
import Theorems.hex_6a.hex_94.Thm_Formalism_L2_KerInert_AlgP_analyticOnNhd_sel
import Theorems.hex_cb.hex_1f.Thm_Formalism_L2_KerInert_AlgP_coefInMv_sel
import Theorems.hex_85.hex_f4.Thm_Formalism_L2_KerInert_AlgP_coefInMv_prod
import Theorems.hex_43.hex_3c.Thm_Formalism_L2_KerInert_AlgP_thZero_unc
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4)
open Formalism.L2.KerInert.AlgP
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (B : Ker.Base D cc δ) (hS : B.StdOK) (N N' : ℕ) (M : IntermediateField ℚ ℂ)
    (hM : CoefInMv B.thMM M) :
    Formalism.MainNotions.TaylorLogMetric.CoefIn D (B.thZero N N') M ∧ AnalyticOnNhd ℂ (B.thZero N N' ∘ (unc D N N').symm) Set.univ := by
  have h := coefInMv_prod (fun (b : Fin N' × Fin N) (w : D.what₂.Tau × Fin N' × Fin N → ℂ) => B.thMM (fun t => w (t, b)))
    (fun b => analyticOnNhd_sel _ (thMM_analytic B hS) (fun t => (t, b))) M
    (fun b => coefInMv_sel _ (thMM_analytic B hS) (fun t => (t, b)) M hM)
  rw [← thZero_unc] at h
  exact ⟨fun α => taylor_mem_of D N N' _ h.2 M h.1 α, h.2⟩
end Formalism.L2.KerInert.AlgP
