-- Prove2me | solution 1 for GlobalTheory.map_eq_maximalIdeal_of_reduced_minimal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:25:10.376487+00:00
-- url     : https://prove2.me/submissions/29daa837-74df-445e-825c-47102409c0e8

import Mathlib
import Definitions.hex_0b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedIdealMapMaximal
import Theorems.hex_ea.hex_ec.Thm_GlobalTheory_exists_mul_mem_of_isRadical_of_minimal
import Theorems.hex_6d.hex_a2.Thm_GlobalTheory_comap_map_eq_maximalIdeal_of_finite_formallyUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {B R : Type} [CommRing B] [CommRing R] (ψ : B →+* R),
    ψ.Finite → ψ.FormallyUnramified → ∀ (Q : Ideal R) [Q.IsPrime] (J : Ideal B), J ≤ Q.comap ψ →
    IsReduced (B ⧸ J) → (∀ P : Ideal B, P.IsPrime → J ≤ P → P ≤ Q.comap ψ → P = Q.comap ψ) →
    J.map ((algebraMap R (Localization.AtPrime Q)).comp ψ) = maximalIdeal (Localization.AtPrime Q) := by
  intro B R _ _ ψ hf hu Q _ J hJ hred hmin
  rw [← comap_map_eq_maximalIdeal_of_finite_formallyUnramified ψ hf hu Q]
  apply le_antisymm (Ideal.map_mono hJ)
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  haveI : (Q.comap ψ).IsPrime := Ideal.comap_isPrime ψ Q
  obtain ⟨s, hs, hsx⟩ := exists_mul_mem_of_isRadical_of_minimal (Q.comap ψ) J
    ((Ideal.isRadical_iff_quotient_reduced J).2 hred) hmin x hx
  have hunit : IsUnit (((algebraMap R (Localization.AtPrime Q)).comp ψ) s) :=
    IsLocalization.map_units (Localization.AtPrime Q) (⟨ψ s, hs⟩ : Q.primeCompl)
  have hmem := Ideal.mem_map_of_mem ((algebraMap R (Localization.AtPrime Q)).comp ψ) hsx
  rw [map_mul] at hmem
  exact Ideal.mem_comap.2 ((Ideal.unit_mul_mem_iff_mem _ hunit).1 hmem)
end GlobalTheory
