-- Prove2me | solution 1 for GlobalTheory.T.valuation_ring_prime_dominance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:11:36.939274+00:00
-- url     : https://prove2.me/submissions/3ac198f4-37e1-47de-bdd7-1d049a4c2540

import Mathlib
import Definitions.hex_ad.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingPrimeDominance
import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingPrimeDominanceStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e3.hex_17.Thm_GlobalTheory_GenericCentre_exists_cdvr_centred_generic
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (A : Type) [CommRing A] [Algebra O A] [Algebra.FiniteType O A] (K : Type) [Field K] [Algebra A K] [Algebra O K] [IsScalarTower O A K], Function.Injective (algebraMap O K) → (∀ x : K, ∃ a b : A, algebraMap A K b ≠ 0 ∧ x * algebraMap A K b = algebraMap A K a) → ∀ p : Ideal A, p.IsPrime → RingHom.ker (algebraMap A K) ≤ p → (maximalIdeal O).map (algebraMap O A) ≤ p → ∀ d : ℕ, (d : Cardinal) ≤ Algebra.trdeg O K → ∃ (T : CDVR) (f : A →+* T.V) (ψ : K →+* T.Fr), (algebraMap T.V T.Fr).comp f = ψ.comp (algebraMap A K) ∧ IsLocalHom (f.comp (algebraMap O A)) ∧ TrdegGe ((maximalIdeal T.V).comap f).ResidueField d := by
  first | exact @GlobalTheory.GenericCentre.exists_cdvr_centred_generic | exact GlobalTheory.GenericCentre.exists_cdvr_centred_generic | (intros; apply GlobalTheory.GenericCentre.exists_cdvr_centred_generic <;> assumption)
end _root_.GlobalTheory.T
