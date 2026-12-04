-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealAdeleComponent.extensionEmbedding_evInf_realAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:31:25.560522+00:00
-- url     : https://prove2.me/submissions/0825aaf9-6291-4acc-b18c-029b710c2c3a

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_99.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExtensionEmbeddingEvInfRealAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealAdeleComponent
open scoped TensorProduct
open GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.CompanionTheory.RealAdeleComponent
theorem _root_.solution {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (t : ℝ) :
    InfinitePlace.Completion.extensionEmbedding w (evInf F w (realAd F t)) = (t : ℂ) := by
  have h := (InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply
    (algebraMap ℝ (mixedEmbedding.mixedSpace F) t)
  have e : evInf F w (realAd F t) = ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
    (algebraMap ℝ (mixedEmbedding.mixedSpace F) t)) w := rfl
  rw [e]
  generalize (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
    (algebraMap ℝ (mixedEmbedding.mixedSpace F) t) = y at h
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply] at h
  by_cases hw : w.IsReal
  · have h1 := congrFun (congrArg Prod.fst h) ⟨w, hw⟩
    have h2 : InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (y w) = t := h1
    rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw, h2]
  · have h1 := congrFun (congrArg Prod.snd h) ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 hw⟩
    exact h1
end GlobalTheory.CompanionTheory.RealAdeleComponent
