-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.weilEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:58:26.889964+00:00
-- url     : https://prove2.me/submissions/7c325eaf-35ca-4f77-89a2-359d8bde1c87

import Definitions.hex_c0.hex_10.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_EtaEx
import Definitions.hex_fc.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ContinuousQuaternaryFormLeft
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_GenRel
import Definitions.hex_c8.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_OpsRel
import Definitions.hex_d2.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_OpsGauss
import Definitions.hex_8d.hex_96.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_IdxEta
import Definitions.hex_d8.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_Generic
import Definitions.hex_13.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_QuadraticFormRationalEmbed
import Definitions.hex_c0.hex_6e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ImportsBis
import Definitions.hex_5f.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ContinuousFiniteAdeleEmbed
import Definitions.hex_96.hex_01.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_Imports
import Definitions.hex_71.hex_88.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_AbMul
import Definitions.hex_ea.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_QuaternaryFourierConstMul
import Definitions.hex_24.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_ActRat
import Definitions.hex_b6.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_WeilEx
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_b0.hex_e6.Thm_UpperTheory_ConvolutionTheory_R2_C_chunk
import Theorems.hex_48.hex_9f.Thm_UpperTheory_ConvolutionTheory_R2_C_cont
import Theorems.hex_57.hex_bb.Thm_UpperTheory_ConvolutionTheory_R2_C_etaEx
import Theorems.hex_e1.hex_ac.Thm_UpperTheory_ConvolutionTheory_R2_C_generic
import Theorems.hex_7d.hex_11.Thm_UpperTheory_ConvolutionTheory_R2_C_idxEta
import Theorems.hex_af.hex_f0.Thm_UpperTheory_ConvolutionTheory_R2_C_level
import Theorems.hex_06.hex_d2.Thm_UpperTheory_ConvolutionTheory_R2_C_opsEx
import Theorems.hex_69.hex_23.Thm_UpperTheory_ConvolutionTheory_R2_C_opsGauss
import Theorems.hex_7f.hex_dd.Thm_UpperTheory_ConvolutionTheory_R2_C_opsRel
import Theorems.hex_f8.hex_6d.Thm_UpperTheory_ConvolutionTheory_R2_C_thOm
import Theorems.hex_7f.hex_29.Thm_UpperTheory_ConvolutionTheory_R2_C_unrOf
import Theorems.hex_d8.hex_5a.Thm_UpperTheory_ConvolutionTheory_R2_D_comm
import Theorems.hex_3d.hex_8f.Thm_UpperTheory_ConvolutionTheory_R2_D_lEx
import Theorems.hex_a6.hex_d5.Thm_UpperTheory_ConvolutionTheory_R2_D_thL
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.C
namespace UpperTheory.ConvolutionTheory.R2
theorem _root_.solution :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E), St.WeilEx D := by
  intro F E _ _ _ _ _ _ _ D
  have hδ : D.δ ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    intro h
    have := D.neg (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w))
    rw [h, map_zero] at this
    exact lt_irrefl _ this
  obtain ⟨η, hq, hsq, hn, hk⟩ := etaEx F E D
  obtain ⟨O⟩ := opsEx F D.δ η.1 hδ
  obtain ⟨Om, h1, h2, h3⟩ := chunk F _ O.N O.M O.W (opsRel F D.δ η.1 O hδ hsq)
    (opsGauss F D.δ η.1 O hδ hsq (idxEta F E D η.1 hsq hk)) (generic F)
  have hO : IsOm D.δ η.1 Om :=
    ⟨fun b φ v => h1 b ▸ O.N_apply b φ v, fun a φ v => h2 a ▸ O.M_apply a φ v, fun φ v => h3 ▸ O.W_apply φ v⟩
  obtain ⟨L, hL⟩ := UpperTheory.ConvolutionTheory.R2.D.lEx F E D
  exact ⟨{
    η := η, Om := Om, L := L, quad := hq, η_sq := hsq, η_norm := hn, Om_n := hO.n, Om_m := hO.m, Om_w := hO.w, L_apply := hL
    comm := UpperTheory.ConvolutionTheory.R2.D.comm F E D η.1 Om L hn hO.n hO.m hO.w hL
    th_Om := thOm F D.δ η.1 Om hδ hO
    th_L := fun γ φ => by
      rw [← UpperTheory.ConvolutionTheory.R2.D.thL F E D γ φ.1]
      exact congrArg Th (funext (hL _ φ))
    level := level F D.δ η.1 Om hO
    unr := fun φ => unrOf F _ (level F D.δ η.1 Om hO φ)
    cont := cont F D.δ η.1 Om η.2.1 hO }⟩
end UpperTheory.ConvolutionTheory.R2
