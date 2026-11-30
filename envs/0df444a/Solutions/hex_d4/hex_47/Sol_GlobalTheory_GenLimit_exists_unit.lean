-- Prove2me | solution 1 for GlobalTheory.GenLimit.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:59:21.469307+00:00
-- url     : https://prove2.me/submissions/c57ba05d-6606-4c75-9b7e-53aaea4827f8

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_GenLimit_exists_section
import Theorems.hex_13.hex_c8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_rp__e27165827f88
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GenLimit
variable {I : Type} [Category.{0} I] [IsCofiltered I] (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
include hc
namespace GlobalTheory.GenLimit
theorem _root_.solution [∀ i, QuasiSeparatedSpace (D.obj i)] {i : I} (U : (D.obj i).Opens)
    (hU : IsCompact (U : Set (D.obj i))) (s : Γ(c.pt, c.π.app i ⁻¹ᵁ U)ˣ) :
    ∃ (j : I) (f : j ⟶ i) (t : Γ(D.obj j, D.map f ⁻¹ᵁ U)ˣ),
      ∀ z, c.π.app i z ∈ U → gm (c.π.app j) z _ t = gm (𝟙 c.pt) z _ s := by
  obtain ⟨j, f, t, e, ht⟩ := exists_section D c hc U hU s.val
  have e' : c.π.app j ⁻¹ᵁ (D.map f ⁻¹ᵁ U) = c.π.app i ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, c.w]
  have h1 : c.π.app j ⁻¹ᵁ (D.map f ⁻¹ᵁ U) ≤ c.π.app j ⁻¹ᵁ (D.obj j).basicOpen t := by
    have := Scheme.basicOpen_appLE (c.π.app j) _ _ e t
    rw [ht] at this
    exact e'.le.trans (((c.pt.basicOpen_of_isUnit s.isUnit).symm.trans this).le.trans inf_le_right)
  obtain ⟨k, g, hg⟩ := exists_map_preimage_le_map_preimage D c hc
    ((D.map f).isCompact_preimage hU) h1
  have e₂ : D.map (g ≫ f) ⁻¹ᵁ U ≤ D.map g ⁻¹ᵁ (D.map f ⁻¹ᵁ U) := by
    rw [D.map_comp]; exact le_rfl
  have hu : IsUnit ((D.map g).appLE _ _ e₂ t) := by
    refine RingedSpace.isUnit_of_isUnit_germ (D.obj k).toRingedSpace _ _ fun x hx => ?_
    refine ((D.obj k).mem_basicOpen _ x hx).1 ?_
    rw [Scheme.basicOpen_appLE]
    exact ⟨hx, hg (e₂ hx)⟩
  refine ⟨k, g ≫ f, hu.unit, fun z hz => ?_⟩
  have e₃ : c.π.app i ⁻¹ᵁ U ≤ c.π.app k ⁻¹ᵁ (D.map (g ≫ f) ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, c.w]
  rw [← gm_rp₁ (c.π.app k) z _ _ e₃ hz]
  congr 1
  apply Units.ext
  rw [← ht]
  show ((D.map g).appLE _ _ e₂ ≫ (c.π.app k).appLE _ _ e₃) t = _
  rw [Scheme.Hom.appLE_comp_appLE]
  have w : c.π.app k ≫ D.map g = c.π.app j := c.w g
  congr 2
  simp only [w]
end GlobalTheory.GenLimit
