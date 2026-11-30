-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceJac.valuation_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:53:23.110732+00:00
-- url     : https://prove2.me/submissions/920cf8ca-1b7b-4114-9bcb-2c24dde9e506

import Mathlib
import Definitions.hex_be.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGoodPoly
import Definitions.hex_92.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FaithfulIntegralClosure
import Theorems.hex_96.hex_c5.Thm_GlobalTheory_CompanionTheory_TraceJac_faithful_integralClosure
import Theorems.hex_cf.hex_48.Thm_GlobalTheory_CompanionTheory_TraceJac_mem_prime
import Theorems.hex_24.hex_03.Thm_GlobalTheory_CompanionTheory_TraceJac_exists_den
import Theorems.hex_f9.hex_c7.Thm_GlobalTheory_CompanionTheory_TraceJac_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceJac
variable {R F L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
open IsDedekindDomain
include F
namespace GlobalTheory.CompanionTheory.TraceJac
theorem _root_.solution (hnat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) (π : R) (hπ : Irreducible π)
    [IsDedekindDomain (integralClosure R L)] [IsFractionRing (integralClosure R L) L]
    [IsPrincipalIdealRing (integralClosure R L)]
    (P : HeightOneSpectrum (integralClosure R L)) (E' : Derivation ℤ L L)
    (I : Ideal (integralClosure R L))
    (hI : ∀ r : R, ∃ s ∈ I, E' (algebraMap R L r) = algebraMap (integralClosure R L) L s)
    (hR' : ∀ r : R, ∃ r' : R, E' (algebraMap R L r) = algebraMap R L r')
    (hπ' : ∃ s : integralClosure R L, E' (algebraMap R L π) =
      algebraMap (integralClosure R L) L (algebraMap R _ π * s)) :
    (∀ x : integralClosure R L, P.valuation L (E' (algebraMap _ L x)) ≤ 1) ∧
    (I ≤ P.asIdeal → ∀ x : integralClosure R L, P.valuation L (E' (algebraMap _ L x)) < 1) := by
  haveI := faithful_integralClosure (R := R) (F := F) (L := L)
  haveI : Module.Finite R (integralClosure R L) := IsIntegralClosure.finite R F L (integralClosure R L)
  obtain ⟨ϖ, hϖ⟩ := (IsPrincipalIdealRing.principal P.asIdeal).principal
  have hπ0 : algebraMap R (integralClosure R L) π ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R (integralClosure R L))).mpr hπ.ne_zero
  have hmem := mem_prime π hπ P.asIdeal P.ne_bot
  have hdiv : ϖ ∣ algebraMap R (integralClosure R L) π := by
    rw [hϖ] at hmem
    exact Ideal.mem_span_singleton.mp hmem
  have hπ'' : ∃ s, E' (algebraMap (integralClosure R L) L (algebraMap R (integralClosure R L) π)) =
      algebraMap (integralClosure R L) L (algebraMap R (integralClosure R L) π * s) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact hπ'
  obtain ⟨δ, hδ0, hδ⟩ := exists_den (R := R) (S := integralClosure R L) (L := L) E' hR'
  have hle : ∀ x : integralClosure R L, P.valuation L (algebraMap _ L x) ≤ 1 :=
    fun x => P.valuation_le_one x
  have hlt : ∀ x : integralClosure R L, P.valuation L (algebraMap _ L x) < 1 ↔ ϖ ∣ x := by
    intro x
    rw [P.valuation_lt_one_iff_mem, hϖ]
    exact Ideal.mem_span_singleton
  have hc := core hnat (P.valuation L) ϖ hle hlt E' I hI _ hπ0 hdiv hπ'' δ hδ0 hδ
  refine ⟨hc.1, fun hIP => hc.2.2 (by rw [hϖ] at hIP; exact hIP)⟩
end GlobalTheory.CompanionTheory.TraceJac
