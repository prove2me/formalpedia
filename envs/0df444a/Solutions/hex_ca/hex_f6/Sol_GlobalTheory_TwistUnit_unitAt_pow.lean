-- Prove2me | solution 1 for GlobalTheory.TwistUnit.unitAt_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:05:08.679802+00:00
-- url     : https://prove2.me/submissions/951f00ff-1ffb-48a9-a91b-f841bac846a4

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_e7.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LiftOUnique
import Definitions.hex_bd.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SquareUnits
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_cd.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_isUnit_sval
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_52.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_formEq_of_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.TwistUnit
open ReciprocityTheory.ChartRestriction.G.H1.SquareUnits TopologicalSpace
namespace GlobalTheory.TwistUnit
theorem _root_.solution (hample : AmpleSt) {S : Scheme.{0}} [IsLocallyNoetherian S] [IsAffine S] (P : PolAV S) (n : ℕ)
    (hn : 4 ≤ n) {Y : Scheme.{0}} (g : Y ⟶ P.A.left) (y : Y) :
    UnitAt P.L (K := Fin 1) (fun _ => g) (fun _ => (n : ℤ)) y := by
  have : IsIso (P.A.hom ⁻¹ᵁ ⊤).ι := inferInstanceAs (IsIso P.A.left.topIso.hom)
  let h : Y ⟶ (P.A.hom ⁻¹ᵁ ⊤).toScheme := g ≫ inv (P.A.hom ⁻¹ᵁ ⊤).ι
  have hι : h ≫ (P.A.hom ⁻¹ᵁ ⊤).ι = g := by
    show (g ≫ inv (P.A.hom ⁻¹ᵁ ⊤).ι) ≫ (P.A.hom ⁻¹ᵁ ⊤).ι = g
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨hgen, -⟩ := hample _ P n hn
  obtain ⟨M, s, hcov⟩ := hgen ⊤ (isAffineOpen_top _)
  obtain ⟨i, hi⟩ : ∃ i, h y ∈ nonzeroLocus (s i) := Opens.mem_iSup.1 (by rw [hcov]; trivial)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 hi
  refine UnitAt.congr P.isLB (φ := fun _ : Fin n => h ≫ (P.A.hom ⁻¹ᵁ ⊤).ι) (ε := fun _ => 1)
    (formEq_of_add fun U _ hh => ?_) ⟨SectionArithmetic.pullSec (s i) h, fun J hJ => ?_⟩
  · simp only [hι]
    simp
  · refine (congrArg IsUnit (SectionArithmetic.sval_pullSec (s i) h (𝟙 _) y hJ)).mpr ?_
    rw [Category.id_comp]
    exact SectionArithmetic.isUnit_sval (s i) h y hJ j hj
end GlobalTheory.TwistUnit
