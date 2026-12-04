-- Prove2me | solution 1 for GlobalTheory.AmpleDedekind.range_spMap_fractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:47:49.567328+00:00
-- url     : https://prove2.me/submissions/d94ef58b-676d-4906-bbce-1d4a18dbed9b

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_55.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecNeZeroOfLbIso
import Definitions.hex_4f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RelAmpleOfGenericIsogenousDedekind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.AmpleDedekind
namespace GlobalTheory.AmpleDedekind
theorem _root_.solution (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] : Set.range (spMap (algebraMap R K)) = {genericPoint (Sp R)} := by
  have h : ∀ p : Sp K, spMap (algebraMap R K) p = genericPoint (Sp R) := fun p => by
    rw [genericPoint_eq_bot_of_affine]
    refine PrimeSpectrum.ext ?_
    change Ideal.comap (algebraMap R K) (PrimeSpectrum.asIdeal p) = ⊥
    have hp : PrimeSpectrum.asIdeal p = ⊥ := Ideal.eq_bot_of_prime (K := K) _ (h := p.isPrime)
    rw [hp]
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)
  exact Set.eq_singleton_iff_unique_mem.2
    ⟨⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K), h _⟩, by rintro _ ⟨p, rfl⟩; exact h p⟩
end GlobalTheory.AmpleDedekind
