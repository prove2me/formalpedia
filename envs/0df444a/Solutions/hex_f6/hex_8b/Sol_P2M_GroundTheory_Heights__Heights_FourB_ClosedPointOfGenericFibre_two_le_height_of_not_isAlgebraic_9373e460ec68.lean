-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_two_le_height_of_not_isAlgebraic_9373e460ec68
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:09:03.323643+00:00
-- url     : https://prove2.me/submissions/8090c34c-f76b-42d2-89fb-574b806e97c5

import Mathlib
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsClosedPointGenericFibre
import Definitions.hex_cf.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAB
import Definitions.hex_11.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PClosedPointOfGenericFibre
import Theorems.hex_67.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_height_eq_of_isMaximal_of_finiteType_int_7db1a8c36fee
import Theorems.hex_ae.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_finiteType_int_979adcde31c2
import Theorems.hex_1f.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_comap_ne_bot_of_isMaximal_2db500e960e1
import Theorems.hex_01.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_two_le_height_of_lt_edc3bc8cef46

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open IsDedekindDomain NumberField
open GroundTheory.Heights₂.Heights.FourB.ClosedPointOfGenericFibre
namespace GroundTheory.Heights₂.Heights.FourB.ClosedPointOfGenericFibre
theorem _root_.solution (F : Type) [Field F] [NumberField F] (R : Type)
    [CommRing R] [IsDomain R] [Algebra (𝓞 F) R] [Algebra.FiniteType (𝓞 F) R]
    (hinj : Function.Injective (algebraMap (𝓞 F) R)) (hna : ¬ Algebra.IsAlgebraic (𝓞 F) R)
    (M : Ideal R) (hM : M.IsMaximal) : 2 ≤ M.height := by
  set T := Algebra.algebraMapSubmonoid R (nonZeroDivisors (𝓞 F)) with hTdef
  have hT : T ≤ nonZeroDivisors R := by
    rintro _ ⟨c, hc, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hc))
  have : IsDomain (Localization T) := IsLocalization.isDomain_localization hT

  have hS : ¬ IsField (Localization T) := by
    intro hS
    let : Field (Localization T) := hS.toField
    have : IsLocalization (Submonoid.map (algebraMap (𝓞 F) R) (nonZeroDivisors (𝓞 F)))
        (Localization T) := Localization.isLocalization
    have : Algebra.FiniteType (FractionRing (𝓞 F)) (Localization T) :=
      RingHom.finiteType_localizationPreserves (algebraMap (𝓞 F) R) (nonZeroDivisors (𝓞 F))
        (FractionRing (𝓞 F)) (Localization T) (RingHom.finiteType_algebraMap.mpr inferInstance)
    have : Module.Finite (FractionRing (𝓞 F)) (Localization T) :=
      finite_of_finite_type_of_isJacobsonRing _ _
    have : Algebra.IsAlgebraic (𝓞 F) (Localization T) :=
      (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing (𝓞 F))).mpr inferInstance
    exact hna (Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom (𝓞 F) R (Localization T))
      (IsLocalization.injective (Localization T) hT))
  obtain ⟨n, hn⟩ := Ideal.exists_maximal (Localization T)
  have hn0 : n ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hn hS
  set P := n.comap (algebraMap R (Localization T)) with hPdef
  have hPp : P.IsPrime := Ideal.comap_isPrime _ _
  have hP0 : P ≠ ⊥ := by
    intro h
    apply hn0
    rw [← IsLocalization.map_under T (Localization T) n]
    change Ideal.map _ P = ⊥
    rw [h, Ideal.map_bot]
  have hPO : P.comap (algebraMap (𝓞 F) R) = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [Ideal.mem_bot]
    by_contra hc0
    have hu : IsUnit (algebraMap R (Localization T) (algebraMap (𝓞 F) R c)) :=
      IsLocalization.map_units (Localization T)
        (⟨algebraMap (𝓞 F) R c, c, mem_nonZeroDivisors_of_ne_zero hc0, rfl⟩ : T)
    exact hn.ne_top (Ideal.eq_top_of_isUnit_mem _ hc hu)
  have hPmax : ¬ P.IsMaximal := fun h => comap_ne_bot_of_isMaximal F R P h hPO
  obtain ⟨M', hM', hPM'⟩ := Ideal.exists_le_maximal P hPp.ne_top
  have hlt : P < M' := lt_of_le_of_ne hPM' (fun h => hPmax (h ▸ hM'))
  have h2 := two_le_height_of_lt hP0 hlt
  have := finiteType_int F R
  rwa [height_eq_of_isMaximal_of_finiteType_int R M M' hM hM']
end GroundTheory.Heights₂.Heights.FourB.ClosedPointOfGenericFibre
