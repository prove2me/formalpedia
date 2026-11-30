-- Prove2me | solution 1 for PositivityTheory.Xgn.FunctionAtPoint.germ_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:52:29.846205+00:00
-- url     : https://prove2.me/submissions/d4a1fb6b-4920-4cb9-9208-0c4d624612db

import Mathlib
import Definitions.hex_7c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdealStatement
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_96.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecStalkSpecializesComp
import Definitions.hex_91.hex_80.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsFunctionAtPoint
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_29.hex_f5.Thm_GlobalTheory_CartierDual_map_injective
import Theorems.hex_b0.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_LieStalk_spMap_genMap_fromSpecStalk
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FunctionAtPoint
namespace PositivityTheory.Xgn.FunctionAtPoint
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) {R : Type} [CommRing R]
    (φ : R →+* Ω) (hφ : Function.Injective φ) (x : Spec (CommRingCat.of R) ⟶ X) (hx : spMap φ ≫ x = ξ)
    (z : Spec (CommRingCat.of R)) (hz : genPt ξ ⤳ x z) (a : X.presheaf.stalk (x z)) :
    ∃ r s : R, s ∉ z.asIdeal ∧ φ s * genMap ξ ⟨x z, hz⟩ a = φ r ∧ (r ∉ z.asIdeal → IsUnit a) := by
  haveI : z.asIdeal.IsPrime := PrimeSpectrum.isPrime z
  letI alg : Algebra R ((Spec (CommRingCat.of R)).presheaf.stalk z) := StructureSheaf.stalkAlgebra R z
  haveI loc : IsLocalization.AtPrime ((Spec (CommRingCat.of R)).presheaf.stalk z) z.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R z
  have hu : ∀ s : z.asIdeal.primeCompl, IsUnit (φ s) := by
    intro s
    refine IsUnit.mk0 _ fun h => s.2 ?_
    have h0 : (s : R) = 0 := hφ (h.trans (map_zero φ).symm)
    rw [h0]
    exact z.asIdeal.zero_mem
  let lam : (Spec (CommRingCat.of R)).presheaf.stalk z →+* Ω := IsLocalization.lift (M := z.asIdeal.primeCompl) hu
  let lam' : (Spec (CommRingCat.of R)).presheaf.stalk z ⟶ CommRingCat.of Ω := CommRingCat.ofHom lam
  have hlam : ∀ r : R, lam (algebraMap R _ r) = φ r := fun r => IsLocalization.lift_eq hu r
  have e0 : (Spec (CommRingCat.of R)).fromSpecStalk z =
      Spec.map (CommRingCat.ofHom (algebraMap R ((Spec (CommRingCat.of R)).presheaf.stalk z))) :=
    Spec.fromSpecStalk_eq' _ _
  have e1 : Spec.map (CommRingCat.ofHom lam) ≫ (Spec (CommRingCat.of R)).fromSpecStalk z = spMap φ := by
    rw [e0, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext hlam
  have e2 : Spec.map (x.stalkMap z ≫ lam') ≫ X.fromSpecStalk (x z) = ξ := by
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x) e1).trans hx)
  have e3 : spMap (genMap ξ ⟨x z, hz⟩) ≫ X.fromSpecStalk (x z) = ξ :=
    GlobalTheory.CompanionTheory.Ar.LieStalk.spMap_genMap_fromSpecStalk ⟨x z, hz⟩
  have e4 : x.stalkMap z ≫ lam' = CommRingCat.ofHom (genMap ξ ⟨x z, hz⟩) :=
    Spec.map_injective ((cancel_mono (X.fromSpecStalk (x z))).1 (e2.trans e3.symm))
  have e5 : lam ((x.stalkMap z).hom a) = genMap ξ ⟨x z, hz⟩ a := ConcreteCategory.congr_hom e4 a
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj z.asIdeal.primeCompl ((x.stalkMap z).hom a)
  refine ⟨r, s, s.2, ?_, fun hr => ?_⟩
  · rw [← e5, ← hlam, ← hlam, ← map_mul, mul_comm]
    exact congrArg lam hrs
  · have h1 : IsUnit (algebraMap R ((Spec (CommRingCat.of R)).presheaf.stalk z) r) :=
      IsLocalization.map_units _ (⟨r, hr⟩ : z.asIdeal.primeCompl)
    rw [← hrs] at h1
    exact isUnit_of_map_unit (x.stalkMap z).hom a (isUnit_of_mul_isUnit_left h1)
end PositivityTheory.Xgn.FunctionAtPoint
