-- Prove2me | solution 1 for GlobalTheory.AbDual.trR_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:11:27.453544+00:00
-- url     : https://prove2.me/submissions/89e43e9e-a7a6-4956-8575-1b6687498099

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Theorems.hex_cf.hex_4a.Thm_GlobalTheory_AbDual_left_ext
import Theorems.hex_88.hex_bf.Thm_GlobalTheory_AbDual_liftPt_left
import Theorems.hex_13.hex_81.Thm_GlobalTheory_AbDual_lift_left_fst
import Theorems.hex_5f.hex_ce.Thm_GlobalTheory_AbDual_lift_left_snd
import Theorems.hex_2f.hex_3e.Thm_GlobalTheory_AbDual_lift_trR
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GlobalTheory.AbDual.lift_left_fst
attribute [reassoc] GlobalTheory.AbDual.lift_left_snd

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S S' : Scheme.{0}} {b : S' ⟶ S}
variable {A B : Over S} [GrpObj A] [GrpObj B] {A' B' : Over S'} [GrpObj A'] [GrpObj B']
  {f : A'.left ⟶ A.left} {g : B'.left ⟶ B.left} {h : (A' ⊗ B').left ⟶ (A ⊗ B).left}
namespace GlobalTheory.AbDual
theorem _root_.solution (hf : IsGrpPullback A' A b f) (T : Over S') :
    (lift (pushP hf (s := (A' ⊗ T).hom) rfl (fst A' T))
      (Over.homMk (snd A' T).left (by show _ ≫ T.hom ≫ b = _ ≫ b; rw [← Category.assoc, Over.w (snd A' T)]) :
        Over.mk ((A' ⊗ T).hom ≫ b) ⟶ Over.mk (T.hom ≫ b))).left ≫ (trR hf T).left = 𝟙 _ := by
  rw [lift_trR]
  apply left_ext
  · rw [lift_left_fst]
    refine Eq.trans ?_ (Category.id_comp _).symm
    apply hf.1.hom_ext
    · rw [liftPt_left]
      rfl
    · exact ((Over.w _).trans (Over.w (snd A' T))).trans (Over.w (fst A' T)).symm
  · rw [lift_left_snd]
    exact (Category.id_comp _).symm
end GlobalTheory.AbDual
