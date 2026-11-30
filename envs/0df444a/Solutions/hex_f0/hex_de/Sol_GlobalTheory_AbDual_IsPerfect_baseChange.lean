-- Prove2me | solution 1 for GlobalTheory.AbDual.IsPerfect.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:01:16.403132+00:00
-- url     : https://prove2.me/submissions/394eb751-d87f-4cfc-9f4b-a50d68c53f49

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Theorems.hex_12.hex_f8.Thm_GlobalTheory_AbDual_pt_ext
import Theorems.hex_e8.hex_f7.Thm_GlobalTheory_AbDual_one_left_comp
import Theorems.hex_55.hex_99.Thm_GlobalTheory_AbDual_evc_eq
import Theorems.hex_37.hex_72.Thm_GlobalTheory_AbDual_evc_trR
import Theorems.hex_93.hex_65.Thm_GlobalTheory_AbDual_evc_trL
import Theorems.hex_28.hex_a0.Thm_GlobalTheory_AbDual_evc_one_left
import Theorems.hex_ab.hex_aa.Thm_GlobalTheory_AbDual_evc_one_right
import Theorems.hex_ca.hex_00.Thm_GlobalTheory_AbDual_triv_ev_iff
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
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
namespace IsPerfect
theorem _root_.solution (hf : IsGrpPullback A' A b f) (hg : IsGrpPullback B' B b g)
    (h₁ : h ≫ (fst A B).left = (fst A' B').left ≫ f) (h₂ : h ≫ (snd A B).left = (snd A' B').left ≫ g)
    {P : LB (A ⊗ B).left} {P' : LB (A' ⊗ B').left} (hP' : P'.IsLB) (e : LBIso (P.pull h) P')
    (hd : IsPerfect A B P) : IsPerfect A' B' P' := by
  refine ⟨hP', (triv_ev_iff hP' _ _).2 ?_, (triv_ev_iff hP' _ _).2 ?_, fun T x hx ↦ ?_, fun T x hx ↦ ?_⟩
  · rw [evc_eq h₁ h₂ hd.isLB hP' e (1 : B' ⟶ A') (𝟙 B') (1 : Over.mk (B'.hom ≫ b) ⟶ A) (pushP hg (s := B'.hom) rfl (𝟙 B'))
      (one_left_comp hf rfl) rfl]
    exact evc_one_left hd.isLB hd.zero_left _
  · rw [evc_eq h₁ h₂ hd.isLB hP' e (𝟙 A') (1 : A' ⟶ B') (pushP hf (s := A'.hom) rfl (𝟙 A')) (1 : Over.mk (A'.hom ≫ b) ⟶ B) rfl
      (one_left_comp hg rfl)]
    exact evc_one_right hd.isLB hd.zero_right _
  · have h0 := hd.ker_left _ (pushP hf (s := T.hom) rfl x) ((triv_ev_iff hd.isLB _ _).2 (by
      rw [← evc_trL hf hg h₁ h₂ hd.isLB hP' e, (triv_ev_iff hP' _ _).1 hx, map_zero]))
    exact pt_ext hf ((congrArg (fun z ↦ z.left) h0).trans (one_left_comp hf (s := T.hom) rfl).symm)
  · have h0 := hd.ker_right _ (pushP hg (s := T.hom) rfl x) ((triv_ev_iff hd.isLB _ _).2 (by
      rw [← evc_trR hf hg h₁ h₂ hd.isLB hP' e, (triv_ev_iff hP' _ _).1 hx, map_zero]))
    exact pt_ext hg ((congrArg (fun z ↦ z.left) h0).trans (one_left_comp hg (s := T.hom) rfl).symm)
end IsPerfect
end GlobalTheory.AbDual
