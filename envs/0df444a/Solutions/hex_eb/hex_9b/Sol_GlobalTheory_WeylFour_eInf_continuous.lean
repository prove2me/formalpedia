-- Prove2me | solution 1 for GlobalTheory.WeylFour.eInf_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:14:36.84648+00:00
-- url     : https://prove2.me/submissions/0a03499e-0fef-4702-a7f4-b179124fad46

import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanSchwartzTraceFourierBijective
import Definitions.hex_1a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFourierTransformSurjectiveIntegral
import Theorems.hex_bf.hex_94.Thm_GlobalTheory_SignedHC_HeInterlace_flip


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.WeylFour
namespace GlobalTheory.WeylFour
theorem _root_.solution {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    (y : κ → mixedEmbedding.mixedSpace F) : Continuous (fun x => eInf x y) := by
  classical
  have hT : Continuous (fun x : κ → mixedEmbedding.mixedSpace F =>
      Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (x ⬝ᵥ y)) :=
    LinearMap.continuous_of_finiteDimensional ((GlobalTheory.ArchFourier.traceDot F κ).flip y)
  unfold eInf
  fun_prop
end GlobalTheory.WeylFour
