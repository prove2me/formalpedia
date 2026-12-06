-- Prove2me | solution 1 for GlobalTheory.FinInclSmall.tmul_mem_intSums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:27:47.294421+00:00
-- url     : https://prove2.me/submissions/89bea6e8-70b5-4989-98b3-75ef13749d12

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_f0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchPartFinIncl
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_fc.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleIntegersScaleSmall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinInclSmall
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.FinInclSmall
theorem _root_.solution (o : 𝓞 E) (a : FiniteAdeleRing (𝓞 F) F) (ha : a ∈ Formalism.UG.intAd F) :
    (o : E) ⊗ₜ[F] a ∈ intSums F E := by
  refine ⟨fun j => ((RingOfIntegers.basis E).repr o j) • a, fun j _ => zsmul_mem ha _, ?_⟩
  have ho : (o : E) = ∑ j, ((RingOfIntegers.basis E).repr o j) • ((RingOfIntegers.basis E j : 𝓞 E) : E) := by
    conv_lhs => rw [← (RingOfIntegers.basis E).sum_repr o]
    push_cast
    rfl
  show ∑ j, ((RingOfIntegers.basis E j : 𝓞 E) : E) ⊗ₜ[F] (((RingOfIntegers.basis E).repr o j) • a) = _
  rw [ho, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
end GlobalTheory.FinInclSmall
