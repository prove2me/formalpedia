-- Prove2me | solution 1 for GlobalTheory.etale_adjoin_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:58:57.696442+00:00
-- url     : https://prove2.me/submissions/ffac9cb9-399c-427d-ae1d-8099e5f28010

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleOfSemilocalDedekindOfBirational
import Theorems.hex_49.hex_f0.Thm_GlobalTheory_etale_adjoinRoot_of_isUnit_derivative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial IsLocalRing
namespace GlobalTheory
theorem _root_.solution (O S : Type*) [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [CommRing S] [IsDomain S] [Algebra O S] (hinj : Function.Injective (algebraMap O S))
    {N : ℕ} (hN : 0 < N) (hu : IsUnit (N : O)) {z : S} (hz : z ^ N = 1) :
    IsIntegral O z ∧ Algebra.Etale O (Algebra.adjoin O {z}) := by
  have hI : IsIntegral O z := ⟨X ^ N - C 1, monic_X_pow_sub_C 1 hN.ne', by simp [hz]⟩
  refine ⟨hI, ?_⟩
  have : FaithfulSMul O S := (faithfulSMul_iff_algebraMap_injective O S).mpr hinj
  have hfm : (minpoly O z).Monic := minpoly.monic hI
  obtain ⟨h, hgh⟩ : minpoly O z ∣ X ^ N - C 1 :=
    minpoly.isIntegrallyClosed_dvd hI (by simp [hz])
  have hpoly : X * derivative (X ^ N - C (1 : O)) = C (N : O) * (X ^ N - C 1) + C (N : O) := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp only [derivative_sub, derivative_X_pow, Nat.add_sub_cancel, map_one, derivative_one,
      sub_zero]
    push_cast
    ring
  have hg0 : AdjoinRoot.mk (minpoly O z) (X ^ N - C 1) = 0 := by
    rw [hgh, AdjoinRoot.mk_eq_zero]; exact dvd_mul_right _ _
  have hd : AdjoinRoot.mk (minpoly O z) (derivative (X ^ N - C (1 : O))) =
      AdjoinRoot.mk (minpoly O z) (derivative (minpoly O z)) * AdjoinRoot.mk (minpoly O z) h := by
    rw [hgh, derivative_mul, map_add, map_mul, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have h1 := congrArg (AdjoinRoot.mk (minpoly O z)) hpoly
  rw [map_mul, hd, map_add, map_mul, hg0, mul_zero, zero_add] at h1
  have hu' : IsUnit (AdjoinRoot.mk (minpoly O z) (C (N : O))) := by
    rw [AdjoinRoot.mk_C]; exact hu.map _
  rw [← h1] at hu'
  have hunit := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu')
  have := etale_adjoinRoot_of_isUnit_derivative hfm hunit
  exact Algebra.Etale.of_equiv (minpoly.equivAdjoin hI)
end GlobalTheory
