-- Prove2me | solution 1 for GlobalTheory.FrameMove.isTorsFrame_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:01:15.361503+00:00
-- url     : https://prove2.me/submissions/77bb21ab-4de3-45ba-8ff7-aa3ea417285a

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_9a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedModelFibre
import Theorems.hex_74.hex_45.Thm_GlobalTheory_FrameMove_base_comm
import Theorems.hex_d4.hex_ad.Thm_GlobalTheory_FrameMove_pow_comm
import Theorems.hex_ef.hex_f2.Thm_GlobalTheory_FrameMove_pow_eq_one_of
import Theorems.hex_e7.hex_70.Thm_GlobalTheory_FrameMove_comp_mulA
import Theorems.hex_e7.hex_89.Thm_GlobalTheory_FrameMove_eSec_mulA
import Theorems.hex_49.hex_db.Thm_GlobalTheory_FrameMove_val_rigT
import Theorems.hex_9e.hex_c7.Thm_GlobalTheory_FrameMove_val_powFrame
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_ConstFam_exists_gen_through
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.UT
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameMove
open GlobalTheory.ConstFam
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {P : PolAV S} {P' : PolAV S'} {φ : P'.A.left ⟶ P.A.left}
  {w : LB.Iso P'.L (P.L.pull φ)} {T : Over S} {T' : Over S'} {h : T'.left ⟶ T.left}
namespace GlobalTheory.FrameMove
theorem _root_.solution (gp : IsGrpPullback P'.A P.A f φ) (hw : w.IsGen)
    {rig : LB.Gen (P.L.pull (eSec P.A))} {rig' : LB.Gen (P'.L.pull (eSec P'.A))}
    (hr : ∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over S')).left) (z : Z) J J', Good P.L z J → Good P'.L z J' →
      rval rig (r ≫ f) z J = wVal w z J J' (r ≫ eSec P'.A) * rval rig' r z J')
    {x : T ⟶ P.A} {x' : T' ⟶ P'.A} (hx : x'.left ≫ φ = h ≫ x.left) {n : ℕ} {τ} (H : IsTorsFrame P rig n x τ)
    {τ' : LB.Gen (LB.LinComb P'.L (Y := T'.left) (K := Fin 1) (fun _ => x'.left) (fun _ => 1))} (hτ' : τ'.IsGen)
    (ht : ∀ (z : T'.left) J J', Good P.L z J → Good P'.L z J' →
      val τ h z J = wVal w z J J' x'.left * val τ' (𝟙 _) z J') : IsTorsFrame P' rig' n x' τ' := by
  obtain ⟨hn, -, α, hα, hN, hc⟩ := H
  have hn' := pow_eq_one_of gp hx hn
  obtain ⟨α', hα', Hα⟩ := exists_gen_through (φ' := ![𝟙 P'.A.left, (mulA P'.A n).left]) (h := φ) hw P.isLB P'.isLB
    (fun k => by
      fin_cases k
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
      · exact pow_comm gp (x := 𝟙 P.A) (x' := 𝟙 P'.A) (h := φ)
          ((Category.id_comp _).trans (Category.comp_id _).symm) n) α hα
  have Hα' : ∀ (Z : Scheme.{0}) (r : Z ⟶ P'.A.left) (z : Z) J J', Good P.L z J → Good P'.L z J' →
      val α (r ≫ φ) z J = wVal w z J J' r ^ ((n : ℤ) ^ 2) * (wVal w z J J' (r ≫ (mulA P'.A n).left))⁻¹ *
        val α' r z J' := fun Z r z J J' hJ hJ' => by
    rw [Hα Z r z J J' hJ hJ', Fin.prod_univ_two]
    simp
  refine ⟨hn', hτ', α', hα', corr_of_val P'.isLB fun y J' hJ' => ?_, corr_of_val P'.isLB fun y J' hJ' => ?_⟩
  · obtain ⟨J, hJ⟩ := exists_good' P.isLB y
    have a : val α (f ≫ eSec P.A) y J = rval rig f y J ^ ((n : ℤ) ^ 2) * (rval rig f y J)⁻¹ :=
      (val_pull hJ α (eSec P.A) f).symm.trans ((val_corr hJ hN f).trans ((val_mul hJ _ _ _).trans
        (congrArg₂ (· * ·) (map_zpow _ _ _) (val_inv _ _))))
    have b := Hα' _ (eSec P'.A) y J J' hJ hJ'
    have c : rval rig f y J = wVal w y J J' (eSec P'.A) * rval rig' (𝟙 _) y J' := hr _ (𝟙 _) y J J' hJ hJ'
    rw [eSec_mulA] at b
    have b' := (congrArg (fun q => val α q y J) (PolBaseChange.eSec_comm gp)).symm.trans b
    have g : val α' (eSec P'.A) y J' = rval rig' (𝟙 _) y J' ^ ((n : ℤ) ^ 2) * (rval rig' (𝟙 _) y J')⁻¹ := by
      have d := a.symm.trans b'
      rw [c] at d
      apply Additive.ofMul.injective
      replace d := congrArg Additive.ofMul d
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow] at d ⊢
      linear_combination (norm := module) -d
    exact (val_pull hJ' α' (eSec P'.A) (𝟙 _)).trans (g.trans ((val_mul hJ' _ _ _).trans
        (congrArg₂ (· * ·) (map_zpow _ _ _) (val_inv _ _))).symm)
  · obtain ⟨J, hJ⟩ := exists_good' P.isLB y
    have a : val τ h y J ^ ((n : ℤ) ^ 2) = val α (h ≫ x.left) y J * rval rig (h ≫ T.hom) y J ^ (1 : ℤ) :=
      (map_zpow _ _ _).symm.trans ((val_corr hJ hc h).trans ((val_mul hJ _ _ _).trans
        (congrArg₂ (· * ·) (val_pull hJ _ _ _) (val_rigT _ _ _ hJ))))
    have b := Hα' _ x'.left y J J' hJ hJ'
    have c : rval rig (T'.hom ≫ f) y J = wVal w y J J' (1 : T' ⟶ P'.A).left * rval rig' T'.hom y J' :=
      hr _ T'.hom y J J' hJ hJ'
    rw [comp_mulA, hn', hx] at b
    rw [b, base_comm gp hx, c, ht y J J' hJ hJ'] at a
    have g : val τ' (𝟙 _) y J' ^ ((n : ℤ) ^ 2) = val α' x'.left y J' * rval rig' T'.hom y J' ^ (1 : ℤ) := by
      apply Additive.ofMul.injective
      replace a := congrArg Additive.ofMul a
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow] at a ⊢
      linear_combination (norm := module) a
    rw [val_powFrame, val_mul hJ', val_pull hJ', val_rigT _ _ _ hJ', Category.id_comp]
    exact g
end GlobalTheory.FrameMove
