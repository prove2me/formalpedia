-- Prove2me | solution 1 for GlobalTheory.AutFunCompare.exists_colSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:45:34.216771+00:00
-- url     : https://prove2.me/submissions/41120144-8f7b-4a17-b5ca-8a48ecba92c9

import Mathlib
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompactStatement
import Definitions.hex_38.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletionStatement
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubringStatement
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)
namespace GlobalTheory.AutFunCompare
theorem _root_.solution (W : Submodule E V.V) :
    ∃ (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) E), LinearIndependent E Cᵀ ∧ colSpan V C = W := by
  let b := Module.finBasis E W
  refine ⟨_, Matrix.of fun i k => V.frame.repr (b k) i, ?_, ?_⟩
  · exact (b.linearIndependent.map' W.subtype W.ker_subtype).map' V.frame.equivFun.toLinearMap
      (LinearEquiv.ker _)
  · have : (fun k => vecOf V ((Matrix.of fun i k => V.frame.repr (b k) i)ᵀ k)) = W.subtype ∘ b := by
      funext k
      exact V.frame.equivFun.symm_apply_apply (b k)
    rw [colSpan, this, Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
end GlobalTheory.AutFunCompare
