-- Prove2me | solution 1 for GlobalTheory.OrderNorm.finsum_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:13:44.788921+00:00
-- url     : https://prove2.me/submissions/e0906816-3bae-4f80-969d-555a37eb5c95

import Mathlib
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
import Theorems.hex_7a.hex_14.Thm_GlobalTheory_NormVal_liesOver_maximalIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing
open GlobalTheory
open GlobalTheory.OrderNorm
namespace GlobalTheory.OrderNorm
theorem _root_.solution {O R : Type*} [CommRing O] [CommRing R] [Algebra O R] (p : Ideal O)
    [p.IsPrime] (A B : Type*) [CommRing A] [Algebra O A] [IsLocalization.AtPrime A p]
    [IsLocalRing A] [CommRing B] [Algebra R B]
    [IsLocalization (Algebra.algebraMapSubmonoid R p.primeCompl) B] [Algebra A B] [Algebra O B]
    [IsScalarTower O R B] [IsScalarTower O A B] [Module.Finite A B]
    [Fintype (MaximalSpectrum B)] (f : PrimeSpectrum R → ℝ) :
    ∑ᶠ (m : PrimeSpectrum R) (_ : m.asIdeal.comap (algebraMap O R) = p), f m =
      ∑ n : MaximalSpectrum B, f (PrimeSpectrum.comap (algebraMap R B) n.toPrimeSpectrum) := by
  classical
  let g : MaximalSpectrum B → PrimeSpectrum R :=
    fun n => PrimeSpectrum.comap (algebraMap R B) n.toPrimeSpectrum
  have hover : ∀ J : Ideal B, (J.comap (algebraMap R B)).comap (algebraMap O R) =
      (J.comap (algebraMap A B)).comap (algebraMap O A) := by
    intro J
    rw [Ideal.comap_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq O R B,
      ← IsScalarTower.algebraMap_eq O A B]
  have hinj : Function.Injective g := by
    intro n₁ n₂ h
    have h' : n₁.asIdeal.under R = n₂.asIdeal.under R := congrArg PrimeSpectrum.asIdeal h
    ext1
    rw [← IsLocalization.map_under (Algebra.algebraMapSubmonoid R p.primeCompl) B n₁.asIdeal,
      ← IsLocalization.map_under (Algebra.algebraMapSubmonoid R p.primeCompl) B n₂.asIdeal, h']
  have hrange : Set.range g = {m : PrimeSpectrum R | m.asIdeal.comap (algebraMap O R) = p} := by
    ext m
    constructor
    · rintro ⟨n, rfl⟩
      have hl := GlobalTheory.NormVal.liesOver_maximalIdeal A n.asIdeal
      have hu : n.asIdeal.comap (algebraMap A B) = IsLocalRing.maximalIdeal A := hl.over.symm
      show (n.asIdeal.comap (algebraMap R B)).comap (algebraMap O R) = p
      rw [hover, hu]
      exact IsLocalization.AtPrime.under_maximalIdeal A p
    · intro hm
      have hm : m.asIdeal.comap (algebraMap O R) = p := hm
      have hdisj : Disjoint ((Algebra.algebraMapSubmonoid R p.primeCompl : Submonoid R) : Set R)
          m.asIdeal := by
        rw [Set.disjoint_left]
        rintro _ ⟨s, hs, rfl⟩ hsm
        apply hs
        rw [← hm]
        exact hsm
      have hJp : (m.asIdeal.map (algebraMap R B)).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint _ B _ m.isPrime hdisj
      have hJc : (m.asIdeal.map (algebraMap R B)).comap (algebraMap R B) = m.asIdeal :=
        IsLocalization.under_map_of_isPrime_disjoint _ B m.isPrime hdisj
      have hJA : (m.asIdeal.map (algebraMap R B)).comap (algebraMap A B) =
          IsLocalRing.maximalIdeal A := by
        have hJO : ((m.asIdeal.map (algebraMap R B)).comap (algebraMap A B)).comap
            (algebraMap O A) = p := by
          rw [← hover, hJc, hm]
        have hJO' : Ideal.under O ((m.asIdeal.map (algebraMap R B)).comap (algebraMap A B)) = p :=
          hJO
        rw [← IsLocalization.map_under p.primeCompl A
          ((m.asIdeal.map (algebraMap R B)).comap (algebraMap A B)), hJO']
        exact IsLocalization.AtPrime.map_eq_maximalIdeal p A
      have hJm : (m.asIdeal.map (algebraMap R B)).IsMaximal :=
        Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) _
          (hJA ▸ IsLocalRing.maximalIdeal.isMaximal A)
      refine ⟨⟨_, hJm⟩, ?_⟩
      ext1
      exact hJc
  calc ∑ᶠ (m : PrimeSpectrum R) (_ : m.asIdeal.comap (algebraMap O R) = p), f m
      = ∑ᶠ m ∈ Set.range g, f m := by rw [hrange]; rfl
    _ = ∑ᶠ n, f (g n) := finsum_mem_range hinj
    _ = ∑ n, f (g n) := finsum_eq_sum_of_fintype _
end GlobalTheory.OrderNorm
