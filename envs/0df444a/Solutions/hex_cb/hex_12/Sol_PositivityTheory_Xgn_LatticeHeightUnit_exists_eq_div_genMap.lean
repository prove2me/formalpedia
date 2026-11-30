-- Prove2me | solution 1 for PositivityTheory.Xgn.LatticeHeightUnit.exists_eq_div_genMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:37:39.770613+00:00
-- url     : https://prove2.me/submissions/995e84a1-d8a8-4bcb-9045-acf6b1f8698e

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_17.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HtWSpanSingleton
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_1b.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateEigenLatticeEq
import Definitions.hex_81.hex_4a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_NatAbsDiscrMemDifferent
import Theorems.hex_63.hex_72.Thm_PositivityTheory_Xgn_LatticeHeightUnit_genMap_germ
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeHeightUnit
namespace PositivityTheory.Xgn.LatticeHeightUnit
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    (hξ : IsCptGen ξ) (p : Cpt ξ) (a : Ω) :
    ∃ u v : X.presheaf.stalk p.1, genMap ξ p v ≠ 0 ∧ a = genMap ξ p u / genMap ξ p v := by
  obtain ⟨W, hW, hpW, -⟩ := exists_isAffineOpen_mem_and_subset (show (p.1 : X) ∈ (⊤ : X.Opens) from trivial)
  have heW : genPt ξ ∈ W := p.2.mem_open W.isOpen hpW
  obtain ⟨w, rfl⟩ := hξ.bij.2 a
  let _ : Algebra Γ(X, W) (X.presheaf.stalk ((⟨genPt ξ, heW⟩ : W) : X)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨genPt ξ, heW⟩
  have _ : IsLocalization.AtPrime (X.presheaf.stalk ((⟨genPt ξ, heW⟩ : W) : X))
      (hW.primeIdealOf ⟨genPt ξ, heW⟩).asIdeal := hW.isLocalization_stalk ⟨genPt ξ, heW⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := IsLocalization.mk'_surjective (S := X.presheaf.stalk ((⟨genPt ξ, heW⟩ : W) : X))
    (hW.primeIdealOf ⟨genPt ξ, heW⟩).asIdeal.primeCompl w
  dsimp only at hfg
  have h2 := IsLocalization.mk'_eq_iff_eq_mul.1 hfg
  have h3 : (X.presheaf.germ W (genPt ξ) heW).hom f =
      (show ↑(X.presheaf.stalk (genPt ξ)) from w) * (X.presheaf.germ W (genPt ξ) heW).hom g := h2
  have hu := IsLocalization.map_units (M := (hW.primeIdealOf ⟨genPt ξ, heW⟩).asIdeal.primeCompl)
    (X.presheaf.stalk ((⟨genPt ξ, heW⟩ : W) : X)) g
  have hu' : IsUnit ((X.presheaf.germ W (genPt ξ) heW).hom g) := hu
  have hne : (Scheme.stalkClosedPointTo ξ).hom ((X.presheaf.germ W (genPt ξ) heW).hom g) ≠ 0 :=
    (hu'.map (Scheme.stalkClosedPointTo ξ).hom).ne_zero
  refine ⟨(X.presheaf.germ W p.1 hpW).hom f, (X.presheaf.germ W p.1 hpW).hom g, ?_, ?_⟩
  · rw [genMap_germ p hpW heW]
    exact hne
  · have h4 : (Scheme.stalkClosedPointTo ξ).hom ((X.presheaf.germ W (genPt ξ) heW).hom f) =
        (Scheme.stalkClosedPointTo ξ).hom w *
          (Scheme.stalkClosedPointTo ξ).hom ((X.presheaf.germ W (genPt ξ) heW).hom g) :=
      (congrArg (Scheme.stalkClosedPointTo ξ).hom h3).trans (map_mul _ _ _)
    rw [genMap_germ p hpW heW, genMap_germ p hpW heW, h4, mul_div_assoc, div_self hne, _root_.mul_one]
end PositivityTheory.Xgn.LatticeHeightUnit
