-- Prove2me | Theorems.hex_2f.hex_13.Thm_GlobalTheory_bijective_locallyConstant_comap_algebraicClosure_tensor
-- name    : GlobalTheory.bijective_locallyConstant_comap_algebraicClosure_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T22:38:38.671576+00:00
-- url     : https://prove2.me/theorems/2f131d3f-f124-5245-a54d-e60098d5aa99
-- title:
--   Global Theory: bijective locally Constant comap algebraic Closure tensor
-- statement:
--   The Global Theory construction uses the bijective locally Constant comap algebraic Closure tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveLocallyConstantComapAlgClosureTensorOfH.lean#L98-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveLocallyConstantComapAlgClosureTensorOfH.lean#L98-L187

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_34.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLocallyConstantComapAlgClosureTensorOfH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory
open IsLocalRing

theorem GlobalTheory.bijective_locallyConstant_comap_algebraicClosure_tensor : ∀ (Λ : Type) (A : Type) [CommRing A] [IsLocalRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] (B : Type) [CommRing B] [Algebra A B] [Algebra.IsIntegral A B], Function.Bijective (fun φ : LocallyConstant (PrimeSpectrum B) Λ => φ.comap ⟨PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] AlgebraicClosure (IsLocalRing.ResidueField A) ⊗[A] B).toRingHom, PrimeSpectrum.continuous_comap _⟩) := by sorry
