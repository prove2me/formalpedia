-- Prove2me | solution 1 for GlobalTheory.AlgTower.relAmple_of_lbIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:32:13.200504+00:00
-- url     : https://prove2.me/submissions/a2fa85c0-17e4-4db7-b3ed-d3538575ade1

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_ae.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianSchemeCubicalBundleExistsAndMapsStatement
import Definitions.hex_1c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfClosedFibre
import Definitions.hex_38.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsVeryAmpleH1Zero
import Definitions.hex_11.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAbelianSchemeOfCompatibleThickeningsStatement
import Definitions.hex_21.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescendedBundleAmpleSpecialFibreStatement
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_7e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPull
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_6f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyAlgebraisationAbelianQuotientTower
import Theorems.hex_23.hex_c2.Thm_GlobalTheory_AbLaw_VeryAmplePull_veryAmpleBy_pull
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_72.hex_d2.Thm_GlobalTheory_SecPullIso_section_pull
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3e.hex_93.Thm_GlobalTheory_Unif_relAmple_iff_veryAmpleBy
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AlgTower
namespace GlobalTheory.AlgTower
theorem _root_.solution {V : Type} [CommRing V] {B : Over (Spec (CommRingCat.of V))} {M H : LB B.left}
    (hM : M.IsLB) (hH : H.IsLB) {n d : ℕ} (hd : 1 ≤ d) {σ : Fin (n + 1) → LB.Sec H} (hva : VeryAmpleBy B.hom H σ)
    (h : LBIso (AbLaw.pw M d) H) : RelAmple B M := by
  have hP := isLB_pw hM d
  obtain ⟨w, hw⟩ : LBIso (AbLaw.pw M d) (H.pull (𝟙 _)) :=
    h.chartPull (chartPullId _) (Geo.Tor.chartPullPull H _ _ rfl)
  choose σ' hσ' using fun j => (GlobalTheory.SecPullIso.section_pull _ _ (𝟙 _) H _ w hH hP hw (σ j)).1.exists
  have hc : 𝟙 B.left ≫ B.hom = B.hom ≫ Spec.map (CommRingCat.ofHom (RingHom.id V)) := by
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Category.comp_id]
  have hci : IsClosedImmersion (pullback.lift (𝟙 B.left) B.hom hc) := by
    have : IsIso (Spec.map (CommRingCat.ofHom (RingHom.id V))) := by
      rw [CommRingCat.ofHom_id, Spec.map_id]; infer_instance
    have : IsIso (pullback.lift (𝟙 B.left) B.hom hc ≫ pullback.fst _ _) := by
      rw [pullback.lift_fst]; infer_instance
    have : IsIso (pullback.lift (𝟙 B.left) B.hom hc) := IsIso.of_isIso_comp_right _ (pullback.fst _ _)
    infer_instance
  exact (GlobalTheory.Unif.relAmple_iff_veryAmpleBy V B M hM).2
    ⟨d, hd, n, σ', GlobalTheory.AbLaw.VeryAmplePull.veryAmpleBy_pull V _ B.hom H n σ hH hva V (RingHom.id V) _ B.hom (𝟙 _)
      hc hci _ w σ' hP hw hσ'⟩
end GlobalTheory.AlgTower
