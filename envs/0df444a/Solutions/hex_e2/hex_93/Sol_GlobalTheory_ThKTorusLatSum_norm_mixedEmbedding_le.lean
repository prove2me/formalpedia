-- Prove2me | solution 1 for GlobalTheory.ThKTorusLatSum.norm_mixedEmbedding_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:21:03.676467+00:00
-- url     : https://prove2.me/submissions/7945d8bf-b484-4174-8e5f-4ebf9a9faaa1

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_3e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumNormLePolynomialScale
import Definitions.hex_52.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSumPolynomialBound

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorusLatSum
open mixedEmbedding
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ThKTorusLatSum
theorem _root_.solution (x : F) : ‖(mixedEmbedding F x : NumberField.mixedEmbedding.mixedSpace F)‖ ≤ ∑ w : InfinitePlace F, w x := by
  have hs : 0 ≤ ∑ w : InfinitePlace F, w x := Finset.sum_nonneg fun w _ => apply_nonneg w x
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hs).mpr fun w => ?_) ((pi_norm_le_iff_of_nonneg hs).mpr fun w => ?_)
  · rw [mixedEmbedding_apply_isReal, InfinitePlace.norm_embedding_of_isReal]
    exact Finset.single_le_sum (f := fun w : InfinitePlace F => w x) (fun w _ => apply_nonneg w x) (Finset.mem_univ _)
  · rw [mixedEmbedding_apply_isComplex, InfinitePlace.norm_embedding_eq]
    exact Finset.single_le_sum (f := fun w : InfinitePlace F => w x) (fun w _ => apply_nonneg w x) (Finset.mem_univ _)
end GlobalTheory.ThKTorusLatSum
