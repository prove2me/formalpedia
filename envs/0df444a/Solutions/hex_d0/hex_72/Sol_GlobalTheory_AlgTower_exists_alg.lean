-- Prove2me | solution 1 for GlobalTheory.AlgTower.exists_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:49:07.941198+00:00
-- url     : https://prove2.me/submissions/61f2abee-ec29-431b-9214-132ecf167195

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
import Theorems.hex_01.hex_ad.Thm_GlobalTheory_AlgTower_lbIso_of_levels
import Theorems.hex_d0.hex_1f.Thm_GlobalTheory_AlgTower_relAmple_of_lbIso
import Theorems.hex_5c.hex_67.Thm_GlobalTheory_AlgTower_isPullback_of_grp
import Theorems.hex_84.hex_88.Thm_GlobalTheory_AlgTower_lbIso_pw_pull
import Theorems.hex_e3.hex_46.Thm_GlobalTheory_AlgTower_exists_cp
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_e1.hex_a9.Thm_GlobalTheory_AbPackage_exists_cp
import Theorems.hex_51.hex_1d.Thm_GlobalTheory_Algebraise_algebraisation
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_73.hex_f9.Thm_GlobalTheory_T_isAbelianScheme_of_compatible_thickenings
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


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
theorem _root_.solution (hG : GlobalFnsSt) (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (V ⧸ (IsLocalRing.maximalIdeal V) ^ (e + 1)))))
    [∀ e, GrpObj (Y e)] [hc : ∀ e, IsCommMonObj (Y e)] (hY : ∀ e, IsAbelianScheme (Y e)) (P : ∀ e, CP (Y e))
    (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left)
    (hβ : ∀ e, IsCPPullback (P e) (P (e + 1)) (thickTrans V _ e) (β e)) (h₀ : RelAmple (Y 0) (P 0).L.L) :
    ∃ (B : Over (Spec (CommRingCat.of V))) (_ : GrpObj B) (_ : IsCommMonObj B) (M : CP B)
      (b : ∀ e, (Y e).left ⟶ B.left), IsAbelianScheme B ∧ RelAmple B M.L.L ∧
      (∀ e, IsCPPullback (P e) M (thick V _ e) (b e)) ∧ ∀ e, β e ≫ b (e + 1) = b e := by
  have hg : ∀ e, IsGrpPullback (Y e) (Y (e + 1)) (thickTrans V _ e) (β e) := fun e => by
    obtain ⟨h, -⟩ := hβ e
    exact h
  have hv : ∀ e, ∃ v : LB.Iso (P e).L.L ((P (e + 1)).L.L.pull (β e)), v.IsGen := fun e => by
    obtain ⟨_, v, h⟩ := hβ e
    exact ⟨v, h.gen⟩
  choose v hv using hv
  have hf : ∀ e, Flat (Y e).hom := fun e => by
    have := (hY e).smooth
    infer_instance
  obtain ⟨B, M, H, b, n, d, σ, hM, hH, -, hva, hd, hb, hbβ, hiso⟩ :=
    GlobalTheory.Algebraise.algebraisation V Y β (fun e => isPullback_of_grp (hg e)) hf (fun e => (P e).L.L) v
      (fun e => ⟨(P e).L.isLB, hv e⟩) h₀
  have hp : IsProjBy B.hom := ⟨H, hH, n, σ, hva⟩
  obtain ⟨grp, comm, hB, hgb⟩ := GlobalTheory.T.isAbelianScheme_of_compatible_thickenings V Y β hg B b hY hc hp hb hbβ
  have hamp : RelAmple B M := relAmple_of_lbIso hM hH hd hva (lbIso_of_levels hG hB hp (isLB_pw hM d) hH hb
    fun e => lbIso_pw_pull hM hH (P e).L.isLB (hiso e).1 (hiso e).2)
  obtain ⟨Q, rfl, hQ⟩ := exists_cp hG hB hp hM hY P hgb fun e => (hiso e).1
  exact ⟨B, grp, comm, Q, b, hB, hamp, hQ, hbβ⟩
end GlobalTheory.AlgTower
