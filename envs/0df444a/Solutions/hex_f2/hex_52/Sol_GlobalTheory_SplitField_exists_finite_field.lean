-- Prove2me | solution 1 for GlobalTheory.SplitField.exists_finite_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:01:22.473039+00:00
-- url     : https://prove2.me/submissions/e5fd69ad-9e59-43e0-8ea4-58ffcb2cdec4

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.SplitField
namespace GlobalTheory.SplitField
theorem _root_.solution {K : Type} [Field K] (S : Set (AlgebraicClosure K)) (hS : S.Finite) : ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K') (f : K' →+* AlgebraicClosure K), (∀ x : K, f (algebraMap K K' x) = algebraMap K (AlgebraicClosure K) x) ∧ S ⊆ Set.range f := by
  haveI := hS.to_subtype
  have hfd : FiniteDimensional K (IntermediateField.adjoin K S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  exact ⟨IntermediateField.adjoin K S, inferInstance, inferInstance, hfd, (IntermediateField.adjoin K S).val.toRingHom,
    fun x => rfl, fun x hx => ⟨⟨x, IntermediateField.subset_adjoin K S hx⟩, rfl⟩⟩
end GlobalTheory.SplitField
