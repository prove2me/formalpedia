-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.theta_fourfold_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:15:22.889196+00:00
-- url     : https://prove2.me/submissions/af3a4e36-5b61-4d63-824f-84d3a437ebd6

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
import Theorems.hex_61.hex_e2.Thm_Formalism_L2_KerInert_AlgP_fourth_tensor_algebraic
import Theorems.hex_d3.hex_8a.Thm_Formalism_L2_KerInert_AlgP_algMv_smul
import Theorems.hex_ca.hex_50.Thm_Formalism_L2_KerInert_AlgP_thMM_analytic
import Theorems.hex_1d.hex_45.Thm_Formalism_L2_KerInert_AlgP_fourth_tensor_theta_eq_kernel
import Theorems.hex_2e.hex_5a.Thm_Formalism_L2_KerInert_AlgP_kerB_analyticAt
import Theorems.hex_21.hex_7a.Thm_Formalism_L2_Ker_Base_thMM_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4)
open Formalism.L2.KerInert.AlgP
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution : ThMMAlg := by
  intro D cc δ B hS hK hKer
  refine fourth_tensor_algebraic _ B.thMM (thMM_analytic B hS) (B.thMM_ne_zero hS) ?_
  rw [fourth_tensor_theta_eq_kernel B hS]
  exact algMv_smul _ hK _ (kerB_analyticAt B hS) hKer
end Formalism.L2.KerInert.AlgP
