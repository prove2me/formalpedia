-- Prove2me | solution 1 for GlobalTheory.LBDescent.exists_unit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:54:35.906138+00:00
-- url     : https://prove2.me/submissions/8c834100-bc61-4bfa-b007-3192e50ecf77

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_61.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleDescentToSubfield
import Theorems.hex_5b.hex_7d.Thm_GlobalTheory_LBDescent_exists_appLE_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.LBDescent
variable {I : Type} [SmallCategory I] [IsCofiltered I]
variable (D : I ⥤ Scheme.{0}) {X : Scheme.{0}} (π : ∀ i, X ⟶ D.obj i)
  (w : ∀ {i j} (f : i ⟶ j), π i ≫ D.map f = π j) (hc : IsLimit (schemeConeOfFamily D π w))
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
omit [∀ i, CompactSpace (D.obj i)]
include hc
namespace GlobalTheory.LBDescent
theorem _root_.solution {i : I} {U : (D.obj i).Opens} (hU : IsCompact (U : Set (D.obj i)))
    (s : Γ(X, π i ⁻¹ᵁ U)ˣ) :
    ∃ (j : I) (f : j ⟶ i) (t : Γ(D.obj j, D.map f ⁻¹ᵁ U)ˣ), ∀ y : X, y ∈ π i ⁻¹ᵁ U →
      gm (π j) y (D.map f ⁻¹ᵁ U) t = gm (𝟙 X) y (π i ⁻¹ᵁ U) s := by
  obtain ⟨j, f, t, ht⟩ := exists_appLE_eq D π w hc hU s.val
  have h₁ : π j ⁻¹ᵁ (D.map f ⁻¹ᵁ U) ≤ π j ⁻¹ᵁ (D.obj j).basicOpen t := by
    have h := X.basicOpen_of_isUnit (ht ▸ s.isUnit)
    rw [Scheme.basicOpen_appLE] at h
    rw [← Scheme.Hom.comp_preimage, w, ← h]
    exact inf_le_right
  obtain ⟨k, g, hg⟩ := exists_map_preimage_le_map_preimage D _ hc
    (QuasiCompact.isCompact_preimage (f := D.map f) _ U.2 hU) h₁
  have le : D.map (g ≫ f) ⁻¹ᵁ U ≤ D.map g ⁻¹ᵁ (D.map f ⁻¹ᵁ U) := by
    rw [D.map_comp, Scheme.Hom.comp_preimage]
  have hu : IsUnit (((D.map g).appLE _ _ le).hom t) := by
    refine (D.obj k).toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => ?_
    refine ((D.obj k).mem_basicOpen _ y hy).1 ?_
    rw [Scheme.basicOpen_appLE]
    exact ⟨hy, hg (le hy)⟩
  refine ⟨k, g ≫ f, hu.unit, fun y hy => Units.ext ?_⟩
  have hy' := cone_preimage_le D π w (g ≫ f) U hy
  rw [gm_val _ y _ hy', gm_val (𝟙 X) y _ hy, IsUnit.unit_spec, ← ht]
  have e : (D.map g).appLE _ _ le ≫ (π k).appLE _ _ (cone_preimage_le D π w (g ≫ f) U) =
      (π j).appLE _ _ (cone_preimage_le D π w f U) := by
    simp only [Scheme.Hom.appLE_comp_appLE, w]
  rw [← e]
  exact (TopCat.Presheaf.germ_res_apply X.presheaf
    (homOfLE (cone_preimage_le D π w (g ≫ f) U)) y hy _).symm
end GlobalTheory.LBDescent
