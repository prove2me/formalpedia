-- Prove2me | solution 1 for GlobalTheory.SmallJets.exists_val_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:04:31.272355+00:00
-- url     : https://prove2.me/submissions/a9cfa420-88ba-4a8b-8336-4a9fd6ff4122

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_82.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_UnivChartLoc
import Definitions.hex_b6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCombinationStrictMinMod
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Definitions.hex_17.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KerJetAugEqSpanTorusUnionQuotient
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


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
open GlobalTheory GlobalTheory.SmallJets
variable {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
namespace GlobalTheory.SmallJets
theorem _root_.solution (c : X → L.ι) (hc : ∀ x, x ∈ L.U (c x)) {A : Type} [CommRing A] [IsLocalRing A]
    (r : Sp A ⟶ Y) (t : LB.Gen (LB.LinComb L φ ε)) : ∃ a : Aˣ, ∀ (Z : Scheme.{0}) (g : Z ⟶ Sp A) (z : Z),
      g z = closedPoint A → (val t (g ≫ r) z (fun ψ => c (ψ z))).val = cst g z a := by
  let j : K → L.ι := fun k => c ((r ≫ φ k) (closedPoint A))
  have hm : ∀ p : Sp A, r p ∈ LB.wchart L φ j := fun p =>
    (Scheme.preimage_eq_top_of_closedPoint_mem (R := .of A) r (U := LB.wchart L φ j)
      (Set.mem_iInter.2 fun k => hc ((r ≫ φ k) (closedPoint A)))).ge (Set.mem_univ p)
  have le : (⊤ : (Sp A).Opens) ≤ r ⁻¹ᵁ LB.wchart L φ j := fun p _ => hm p
  refine ⟨Units.map (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.toMonoidHom (res le (pullU r _ (t.s j))),
    fun Z g z hz => ?_⟩
  have e1 := val_of t (g ≫ r) z (fun ψ => c (ψ z)) j (fun k => congrArg c (by
    show ((g ≫ r) ≫ φ k) z = (r ≫ φ k) (closedPoint A)
    rw [Category.assoc, Scheme.Hom.comp_apply, hz]))
  refine (congrArg Units.val (e1.trans ((gm_pull g r z _ (hm _) _).symm.trans (gm_res g z le trivial _).symm))).trans
    ((gs_unit g z ⊤ trivial _).symm.trans (congrArg (gs g z ⊤) ?_))
  simp
end GlobalTheory.SmallJets
