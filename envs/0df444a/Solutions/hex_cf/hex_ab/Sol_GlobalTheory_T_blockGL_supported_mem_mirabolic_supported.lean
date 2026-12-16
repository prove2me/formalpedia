-- Prove2me | solution 1 for GlobalTheory.T.blockGL_supported_mem_mirabolic_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:08:02.438308+00:00
-- url     : https://prove2.me/submissions/2959044a-2bd3-4c56-b859-c10dc8dfaceb

import Mathlib
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockGLSupportedMemMirabolicSupported
import Mathlib
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadNatZero
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBumpShintani
import Definitions.hex_eb.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWhittakerBumpExtensionSchurComplementStatement
import Definitions.hex_df.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockGLSupportedMemMirabolicSupportedStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_d4.hex_ec.Thm_GlobalTheory_BlockMirabolic_blockGL_mem_mirS
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW Formalism.UG GlobalTheory.LFun Formalism.L2.Host
open scoped ENNReal ComplexConjugate ContDiff
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (m r : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E))),
    ∀ h ∈ GlobalTheory.JSW.supS E (m + 1) S,
      GroundTheory.Automorphic.FourierWhittaker.blockGL (by omega : m + 1 ≤ m + r + 1 + 1) h ∈ GlobalTheory.JSW.mirS E S (m + r + 1) := by
  first | (exact @GlobalTheory.BlockMirabolic.blockGL_mem_mirS) | (exact GlobalTheory.BlockMirabolic.blockGL_mem_mirS) | (intros; apply GlobalTheory.BlockMirabolic.blockGL_mem_mirS  <;> assumption)
end _root_.GlobalTheory.T
