-- Prove2me | solution 1 for GlobalTheory.CoefDuty.Take.exists_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:01:45.342291+00:00
-- url     : https://prove2.me/submissions/818b072e-b53f-4efd-91c5-943902075390

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_33.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefRingTakenOfLocalisationCoefficientExte
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Take
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
namespace GlobalTheory.CoefDuty.Take
theorem _root_.solution {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q) (A B : Type) [CommRing A] [CommRing B]
    [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] [Algebra ℤ_[q] B] [Algebra A B]
    (hφ : ∀ (z : ℤ_[p]) (z' : ℤ_[q]), HEq z z' → algebraMap A B (algebraMap _ _ z) = algebraMap _ _ z') :
    ∃ (_ : Algebra ℤ_[q] A), Module.Finite ℤ_[q] A ∧ IsScalarTower ℤ_[q] A B := by
  subst h
  exact ⟨inferInstance, inferInstance, IsScalarTower.of_algebraMap_eq fun z => (hφ z z HEq.rfl).symm⟩
end GlobalTheory.CoefDuty.Take
