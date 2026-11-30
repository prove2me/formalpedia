-- Prove2me | solution 1 for GlobalTheory.ArcPull.traceFormTwistIso_of_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:37:46.737968+00:00
-- url     : https://prove2.me/submissions/4739905f-3ba7-4889-897c-8644ae5bc6f8

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_45.hex_de.Thm_GlobalTheory_ArcPull_psi_val
import Theorems.hex_23.hex_8a.Thm_GlobalTheory_ArcPull_rig_val
import Theorems.hex_e0.hex_16.Thm_GlobalTheory_ArcPull_tau_val
import Theorems.hex_b8.hex_a7.Thm_GlobalTheory_ArcPull_fracMap_sq
import Theorems.hex_df.hex_6e.Thm_GlobalTheory_ArcPull_cPoint_proj
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'}
variable {D : DegPre R} {D' : DegPre R'} (hD : IsPullDeg φ D D')
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] [Module O D'.X]
namespace GlobalTheory.ArcPull
theorem _root_.solution (hφ : Function.Injective φ) {oa : D.OAct O} {oa' : D'.OAct O}
    (hx : ∀ (a : O) y, hD.xe (a • y) = a • hD.xe y)
    (ho : ∀ a, (oa'.onB.act a).left ≫ proj hD = proj hD ≫ (oa.onB.act a).left) {w0 : O} (h : TraceFormTwistIso D oa w0) :
    TraceFormTwistIso D' oa' w0 := by
  have gp := pull_grp hD
  obtain ⟨u, hu, u₀, hy⟩ := h
  have := oa'.onB.hom w0
  have i₁ : (𝟙 D'.P.A : D'.P.A ⟶ _).left ≫ proj hD = proj hD ≫ (𝟙 D.P.A : D.P.A ⟶ _).left :=
    (Category.id_comp _).trans (Category.comp_id _).symm
  have i₂ : (toUnit D'.P.A ≫ η[D'.P.A]).left ≫ proj hD = proj hD ≫ (toUnit D.P.A ≫ η[D.P.A]).left := by
    show (D'.P.A.hom ≫ eSec D'.P.A) ≫ proj hD = proj hD ≫ D.P.A.hom ≫ eSec D.P.A
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hD.he).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) gp.1.w.symm).trans (Category.assoc _ _ _))))
  obtain ⟨t, ht, vt⟩ := exists_down_om hD.w_gen D.P.isLB D'.P.isLB
    (φ' := ![(padd D'.P.A (𝟙 _) (oa'.onB.act w0)).left, 𝟙 D'.P.A.left, (oa'.onB.act w0).left,
      (toUnit D'.P.A ≫ η[D'.P.A]).left]) (proj hD) (fun k => by
      fin_cases k
      exacts [mul_push gp _ i₁ (ho w0), i₁, ho w0, i₂]) u hu
  have pr : ∀ {T : Over (Sp R')} (x : T ⟶ D'.P.A) {U : Type} [CommGroup U] (h : (T.left ⟶ D'.P.A.left) → U),
      ∏ k : Fin 4, h (x.left ≫ ![(padd D'.P.A (𝟙 _) (oa'.onB.act w0)).left, 𝟙 D'.P.A.left, (oa'.onB.act w0).left,
      (toUnit D'.P.A ≫ η[D'.P.A]).left] k) ^ (![1, -2, -1, 2] : Fin 4 → ℤ) k =
      h (x * (x ≫ oa'.onB.act w0)).left * (h x.left ^ 2)⁻¹ * (h (x ≫ oa'.onB.act w0).left)⁻¹ *
        h (1 : T ⟶ D'.P.A).left ^ 2 := by
    intro T x U _ h
    have a₀ : x ≫ padd D'.P.A (𝟙 _) (oa'.onB.act w0) = x * (x ≫ oa'.onB.act w0) :=
      (MonObj.comp_mul _ _ _).trans (by rw [Category.comp_id])
    have a₁ : x ≫ toUnit D'.P.A ≫ η[D'.P.A] = 1 := MonObj.comp_one (M := D'.P.A) x
    rw [Fin.prod_univ_four]
    show h (x ≫ padd D'.P.A (𝟙 _) (oa'.onB.act w0)).left ^ (1 : ℤ) * h (x.left ≫ 𝟙 _) ^ (-2 : ℤ) *
      h (x ≫ oa'.onB.act w0).left ^ (-1 : ℤ) * h (x ≫ toUnit D'.P.A ≫ η[D'.P.A]).left ^ (2 : ℤ) = _
    rw [a₀, a₁, Category.comp_id]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  refine ⟨t, ht, corr_of_val D'.P.isLB fun y J' hJ' => ?_, fun x => corr_of_val D'.P.isLB fun z J' hJ' => ?_⟩
  · obtain ⟨J, hJ⟩ := DegPull.exists_good' D.P.isLB y
    have o₁ : (1 : 𝟙_ (Over (Sp R')) ⟶ D'.P.A).left = eSec D'.P.A := Category.id_comp _
    have e := vt _ (1 : 𝟙_ (Over (Sp R')) ⟶ D'.P.A).left y J J' hJ hJ'
    rw [pr, MonObj.one_comp, _root_.mul_one, o₁, hD.he] at e
    have e₁ := (val_pull hJ _ _ _).symm.trans ((val_corr hJ u₀ (specOf φ)).trans (val_one _))
    rw [e₁] at e
    rw [val_pull hJ', val_one, Category.id_comp]
    apply Additive.ofMul.injective
    have e' := congrArg Additive.ofMul e
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one] at e' ⊢
    linear_combination (norm := abel) -e'
  · obtain ⟨J, hJ⟩ := DegPull.exists_good' D.P.isLB z
    have sq := fracMap_sq hφ
    have hh : (TK R').hom ≫ spMap φ = genMap hφ ≫ (TK R).hom := (Category.id_comp _).symm.trans sq
    have e := val_corr hJ (hy (hD.xe x)) (genMap hφ)
    have v := vt _ (cP D' (TK R') x).left z J J' hJ hJ'
    rw [pr, cPoint_proj hD _ hh, ← TorusExt.cPoint_smul oa', ← cPoint_add] at v
    have c₀ : ∀ x, (cP D' (TK R') x).left = D'.xK x := fun _ => rfl
    have c₁ : ∀ x, (cP D (TK R) x).left = D.xK x := fun _ => rfl
    simp only [c₀, c₁] at v
    rw [val_mul hJ, val_mul hJ, val_pull hJ, v, ← hx, tau_val hD _ _ sq hJ hJ', psi_val hD _ _ sq hJ hJ',
      rig_val hD _ _ sq hJ hJ'] at e
    simp only [Category.id_comp] at e
    rw [val_mul hJ', val_mul hJ', val_pull hJ', Category.id_comp]
    have e' := congrArg Additive.ofMul e
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow] at e' ⊢
    linear_combination (norm := abel) e'
end GlobalTheory.ArcPull
