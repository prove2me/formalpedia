-- Prove2me | solution 1 for GlobalTheory.DedekindExt.exists_agree_of_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:45:59.528694+00:00
-- url     : https://prove2.me/submissions/aaeffa04-71d9-41b7-b574-100dd9b2ec71

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_ce.hex_7c.Thm_GlobalTheory_ExtUnique_pullback_map_left_fst
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory GlobalTheory.DedekindExt
variable {X X' Y S : Scheme.{0}}
namespace GlobalTheory.DedekindExt
theorem _root_.solution {U T : Scheme.{0}} {k : U ⟶ T} {t : T ⟶ S} [Mono t] {j : U ⟶ S} (hj : k ≫ t = j)
    (G G' : Over S) [GrpObj G] [GrpObj G'] (f : (Over.pullback j).obj G ⟶ (Over.pullback j).obj G') [IsMonHom f]
    (h : ∀ f' : (Over.pullback k).obj ((Over.pullback t).obj G) ⟶ (Over.pullback k).obj ((Over.pullback t).obj G'),
      IsMonHom f' → ∃ F, (Over.pullback k).map F = f') :
    ∃ g : pullback G.hom t ⟶ G'.left, g ≫ G'.hom = pullback.fst G.hom t ≫ G.hom ∧
      Agree (pullback.fst G.hom j) (f.left ≫ pullback.fst G'.hom j) (pullback.fst G.hom t) g := by
  obtain ⟨a, ha, ha'⟩ := grpPullback_iso (isGrpPullback_pullback G j)
    (((isGrpPullback_pullback _ k).comp (isGrpPullback_pullback G t)).congr hj rfl)
  obtain ⟨b, hb, hb'⟩ := grpPullback_iso (isGrpPullback_pullback G' j)
    (((isGrpPullback_pullback _ k).comp (isGrpPullback_pullback G' t)).congr hj rfl)
  obtain ⟨F, hF⟩ := h (a.inv ≫ f ≫ b.hom) inferInstance
  have hF' : (a.hom ≫ (Over.pullback k).map F).left = (f ≫ b.hom).left := by rw [hF, a.hom_inv_id_assoc]
  have hw : F.left ≫ pullback.snd G'.hom t = pullback.snd G.hom t := Over.w F
  have hw' : a.hom.left ≫ pullback.snd ((Over.pullback t).obj G).hom k = pullback.snd G.hom j := Over.w a.hom
  refine ⟨F.left ≫ pullback.fst G'.hom t, ?_, fun Z u u' e => ?_⟩
  · refine (Category.assoc _ _ _).trans ?_
    rw [pullback.condition, pullback.condition, ← hw]
    exact (Category.assoc _ _ _).symm
  · have key : (a.hom.left ≫ pullback.fst ((Over.pullback t).obj G).hom k) ≫ F.left ≫ pullback.fst G'.hom t =
        f.left ≫ pullback.fst G'.hom j := by
      have h₁ := ExtUnique.pullback_map_left_fst k F
      rw [Over.comp_left, Over.comp_left] at hF'
      rw [← hb', ← reassoc_of% hF', reassoc_of% h₁]
      exact Category.assoc _ _ _
    have hfst : (a.hom.left ≫ pullback.fst ((Over.pullback t).obj G).hom k) ≫ pullback.fst G.hom t =
        pullback.fst G.hom j := (Category.assoc _ _ _).trans ha'
    have hu : u = u' ≫ (a.hom.left ≫ pullback.fst ((Over.pullback t).obj G).hom k) := by
      have : Mono (pullback.fst G.hom t) := inferInstance
      rw [← cancel_mono (pullback.fst G.hom t), e]
      exact (congrArg (u' ≫ ·) hfst.symm).trans (Category.assoc _ _ _).symm
    rw [hu]
    exact (Category.assoc _ _ _).trans (congrArg (u' ≫ ·) key)
end GlobalTheory.DedekindExt
