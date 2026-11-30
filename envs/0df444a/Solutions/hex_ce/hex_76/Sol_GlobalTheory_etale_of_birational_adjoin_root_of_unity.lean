-- Prove2me | solution 1 for GlobalTheory.etale_of_birational_adjoin_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:11:18.07151+00:00
-- url     : https://prove2.me/submissions/aaeecf81-9f02-47ff-82be-9e983a6b72cc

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
import Theorems.hex_96.hex_71.Thm_GlobalTheory_etale_of_semilocal_dedekind_of_birational
import Theorems.hex_e9.hex_1c.Thm_GlobalTheory_etale_adjoin_root_of_unity
import Theorems.hex_09.hex_fd.Thm_GlobalTheory_isDomain_and_isIntegrallyClosed_atPrime_of_etale
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution (O S : Type*) [CommRing O] [IsDedekindDomain O]
    [IsLocalRing O] [CommRing S] [IsDomain S] [IsLocalRing S] [Algebra O S]
    (hinj : Function.Injective (algebraMap O S))
    {N : ℕ} (hN : 0 < N) (hu : IsUnit (N : O)) {z : S} (hz : z ^ N = 1)
    (π : O) (hπ : π ≠ 0) (hπ' : algebraMap O S π ∈ maximalIdeal S)
    (hfr : ∀ x : S, ∃ a ∈ Algebra.adjoin O {z}, ∃ b ∈ Algebra.adjoin O {z}, b ≠ 0 ∧ x * b = a) :
    Algebra.Etale O S := by
  classical
  obtain ⟨hI, hA⟩ := etale_adjoin_root_of_unity O S hinj hN hu hz
  have : FaithfulSMul O S := (faithfulSMul_iff_algebraMap_injective O S).mpr hinj
  have hfin : Module.Finite O (Algebra.adjoin O {z}) := (Algebra.adjoin.powerBasis' hI).finite
  have hnoeth : IsNoetherianRing (Algebra.adjoin O {z}) :=
    IsNoetherianRing.of_finite O (Algebra.adjoin O {z})
  have hdim : Ring.DimensionLEOne (Algebra.adjoin O {z}) :=
    Ring.DimensionLEOne.of_isIntegral O (Algebra.adjoin O {z})
  have hic : IsIntegrallyClosed (Algebra.adjoin O {z}) :=
    IsIntegrallyClosed.of_localization_maximal fun p _ _ =>
      (isDomain_and_isIntegrallyClosed_atPrime_of_etale O p (Localization.AtPrime p)).2
  have : IsDedekindRing (Algebra.adjoin O {z}) :=
    { toIsNoetherian := hnoeth, toDimensionLEOne := hdim, toIsIntegralClosure := hic }
  have hmax : Finite (MaximalSpectrum (Algebra.adjoin O {z})) := by
    have hf : ((maximalIdeal O).primesOver (Algebra.adjoin O {z})).Finite :=
      Algebra.QuasiFinite.finite_primesOver _
    have := hf.to_subtype
    refine Finite.of_injective (fun m : MaximalSpectrum (Algebra.adjoin O {z}) =>
      (⟨m.asIdeal, m.isMaximal.isPrime, ?_⟩ : (maximalIdeal O).primesOver (Algebra.adjoin O {z})))
      (fun m m' h => MaximalSpectrum.ext (congrArg Subtype.val h))
    have := m.isMaximal
    exact ⟨(IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := O) m.asIdeal)).symm⟩
  have hq : (maximalIdeal S).comap (algebraMap (Algebra.adjoin O {z}) S) ≠ ⊥ := by
    intro h
    have hmem : algebraMap O (Algebra.adjoin O {z}) π ∈
        (maximalIdeal S).comap (algebraMap (Algebra.adjoin O {z}) S) := by
      rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hπ'
    rw [h, Ideal.mem_bot] at hmem
    exact hπ (hinj (by rw [IsScalarTower.algebraMap_apply O (Algebra.adjoin O {z}) S, hmem,
      map_zero, map_zero]))
  have hfr' : ∀ x : S, ∃ a b : Algebra.adjoin O {z}, b ≠ 0 ∧
      x * algebraMap (Algebra.adjoin O {z}) S b = algebraMap (Algebra.adjoin O {z}) S a := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hfr x
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hb0 (by simpa using congrArg Subtype.val h), hx⟩
  have hAS : Algebra.Etale (Algebra.adjoin O {z}) S :=
    etale_of_semilocal_dedekind_of_birational (Algebra.adjoin O {z}) S
      (fun x y h => Subtype.ext h) hq hfr'
  exact Algebra.Etale.comp O (Algebra.adjoin O {z}) S
end GlobalTheory
