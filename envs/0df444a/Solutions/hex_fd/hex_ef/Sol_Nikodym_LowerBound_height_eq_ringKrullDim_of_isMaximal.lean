-- Prove2me | solution 1 for Nikodym.LowerBound.height_eq_ringKrullDim_of_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:42:18.293546+00:00
-- url     : https://prove2.me/submissions/d680ea21-e383-4a9e-a399-1ddbeacbf112

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_06.hex_a2.Thm_Nikodym_LowerBound_ringKrullDim_le_of_isIntegral
import Theorems.hex_67.hex_1e.Thm_Nikodym_LowerBound_map_under_liesOver_under
import Theorems.hex_65.hex_4d.Thm_Nikodym_LowerBound_height_eq_of_isMaximal_mvPolynomial_fin
import Theorems.hex_9f.hex_d8.Thm_Nikodym_LowerBound_exists_mvPolynomial_algHom_injective_isIntegral
section
namespace Nikodym.LowerBound
open Ideal
section IntegralExtension
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
end IntegralExtension
section MvPolynomial
variable (K : Type*) [Field K]
end MvPolynomial
section AffineDomain
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
end AffineDomain
section Normalized
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] {s : ℕ}
  [Algebra (MvPolynomial (Fin s) K) A] [Algebra.IsIntegral (MvPolynomial (Fin s) K) A]
  [FaithfulSMul (MvPolynomial (Fin s) K) A] [IsNoetherianRing A]
include K in
/-- Blueprint A01 (4), auxiliary: over a fixed Noether normalization in `s` variables, every
maximal ideal of `A` has height `s`. -/
private theorem height_eq_of_isMaximal_aux (𝔪 : Ideal A) [𝔪.IsMaximal] : 𝔪.height = s := by
  set S := MvPolynomial (Fin s) K
  set 𝔫 := 𝔪.under S with h𝔫
  haveI : 𝔫.IsMaximal := Ideal.IsMaximal.under S 𝔪
  haveI := Ideal.over_under (A := S) 𝔪
  haveI : (𝔫.map (algebraMap S A)).LiesOver 𝔫 := map_under_liesOver_under 𝔪
  have hfib : (𝔪.map (Ideal.Quotient.mk (𝔫.map (algebraMap S A)))).height = 0 := by
    have hdim : ringKrullDim (A ⧸ 𝔫.map (algebraMap S A)) ≤ 0 := by
      calc ringKrullDim (A ⧸ 𝔫.map (algebraMap S A))
          ≤ ringKrullDim (S ⧸ 𝔫) := ringKrullDim_le_of_isIntegral
        _ = 0 := ringKrullDim_eq_zero_of_isField
            ((Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔫).mp inferInstance)
    have h := (Ideal.height_le_ringKrullDim_of_isPrime
      (I := 𝔪.map (Ideal.Quotient.mk (𝔫.map (algebraMap S A))))).trans hdim
    rw [← WithBot.coe_zero, WithBot.coe_le_coe] at h
    exact nonpos_iff_eq_zero.mp h
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown 𝔫 𝔪, hfib, add_zero,
    height_eq_of_isMaximal_mvPolynomial_fin K s 𝔫 inferInstance]
end Normalized
section AffineDomain
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
end AffineDomain
section StrictInclusion
variable {R : Type*} [CommRing R]
end StrictInclusion
section PolynomialQuotient
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
end PolynomialQuotient
end Nikodym.LowerBound
end

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
include K
namespace Nikodym.LowerBound
theorem _root_.solution (𝔪 : Ideal A) (h𝔪 : 𝔪.IsMaximal) :
    (𝔪.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨s, g, hinj, hint, hs⟩ := exists_mvPolynomial_algHom_injective_isIntegral K A
  letI : Algebra (MvPolynomial (Fin s) K) A := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) K) A := ⟨hint⟩
  haveI : FaithfulSMul (MvPolynomial (Fin s) K) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  haveI := h𝔪
  rw [height_eq_of_isMaximal_aux K (s := s) 𝔪, hs]
  exact WithBot.coe_natCast s
end Nikodym.LowerBound
