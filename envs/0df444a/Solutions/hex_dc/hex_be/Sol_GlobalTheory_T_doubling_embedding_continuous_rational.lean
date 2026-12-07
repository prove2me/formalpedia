-- Prove2me | solution 1 for GlobalTheory.T.doubling_embedding_continuous_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:40.859914+00:00
-- url     : https://prove2.me/submissions/cff6fb94-1599-4927-97f2-c2a9e99eee57

import Mathlib
import Definitions.hex_04.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingContinuousRational
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_e9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingContinuousRationalStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c6.hex_32.Thm_GlobalTheory_DoublingCont_continuous_and_rat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : ℕ)
    (J : Matrix (Fin d) (Fin d) E) (J₂ : Matrix (Fin (d + d)) (Fin (d + d)) E),
    ∀ i : UA σ J × UA σ J →* UA σ J₂, (∀ h h', mat (i (h, h')) = blkMat finSumFinEquiv (mat h) (mat h')) →
      Continuous i ∧ ∀ δ ∈ ratU σ J, i (1, δ) ∈ ratU σ J₂ := by
  first | exact @GlobalTheory.DoublingCont.continuous_and_rat | exact GlobalTheory.DoublingCont.continuous_and_rat | (intros; apply GlobalTheory.DoublingCont.continuous_and_rat <;> assumption)
end _root_.GlobalTheory.T
