-- Prove2me | solution 1 for GlobalTheory.IdeleAtPlace.tv_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:17.796323+00:00
-- url     : https://prove2.me/submissions/b2678a0b-9063-4834-b0fe-c9091109a47f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleCharacterValue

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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleAtPlace
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.IdeleAtPlace
theorem _root_.solution (w₀ : InfinitePlace F) (ξ : E) : tv w₀ ξ - 1 = idem w₀ ⊗ₜ[F] (ξ - 1) := by
  rw [← tv_one (E := E) w₀, tv, tv, TensorProduct.tmul_sub]
  abel
end GlobalTheory.IdeleAtPlace
