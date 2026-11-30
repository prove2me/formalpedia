-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_symLift_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:41:05.388648+00:00
-- url     : https://prove2.me/submissions/17a56b5a-5117-4151-b8ef-ffb069346d44

import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
import Theorems.hex_b3.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_mul
import Theorems.hex_5a.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_inv
import Theorems.hex_d5.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_pull
import Theorems.hex_75.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_pow
import Theorems.hex_5e.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_sym_half
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_c5.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_gen
import Theorems.hex_98.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_inv
import Theorems.hex_7e.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_mul
import Theorems.hex_41.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pow
import Theorems.hex_bc.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pull
import Theorems.hex_a1.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_cub
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul
import Theorems.hex_66.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_commute_of
import Theorems.hex_c0.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_pow_f
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_92.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genOf_cubN
import Theorems.hex_38.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genOf_rig
import Theorems.hex_f4.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genOf_sym
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_62.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ratio_const
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) (hG : GlobalFnsSt)
  (hA : IsAbelianScheme A)
include c hG hA
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hs : L.IsSymmetric) {T : Over S} (x : T ⟶ A) {k n : ℕ} {k' : ℤ} (hk : k' = k) (hn : Odd n)
    (hxk : x ^ k = 1) (hxn : x ^ n = 1) (hloc : ∀ y : T ⟶ A, y ^ k = 1 → GenOf L.L fun _ _ h => h y.left ^ k) :
    ∃ W : ThetaGrp A L.L k' T, SymLift A L.L k' n x W := by
  subst hk
  obtain ⟨m, rfl⟩ := hn
  let y := x ^ (m + 1)
  have yy : y * y = x := by rw [← pow_add, show m + 1 + (m + 1) = 2 * m + 1 + 1 by ring, pow_succ, hxn, _root_.one_mul]
  have yk : y ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hxk, one_pow]
  have yn : y ^ (2 * m + 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hxn, one_pow]
  obtain ⟨ψ, hψ⟩ := (((genOf_cubN c (fst T A ≫ y) (snd T A) k).mul ((hloc y yk).pull (fst T A).left).inv).mul
    ((genOf_rig (T ⊗ A)).pow k)).gen L.isLB (φ := ![(snd T A).left, (translPt A y).left]) (ε := ![(k : ℤ), -k]) fun U _ h => by
      rw [← MonObj.comp_pow, yk, MonObj.comp_one, _root_.one_mul, Fin.prod_univ_two]
      show h _ ^ (k : ℤ) * h ((fst T A ≫ y) * snd T A).left ^ (-(k : ℤ)) = _ * (h (fst T A ≫ y).left ^ k)⁻¹ * _
      apply Additive.ofMul.injective
      simp only [Matrix.cons_val_zero, ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow]
      module
  obtain ⟨P, hP⟩ := (genOf_sym hs (𝟙 A)).inv.gen L.isLB (φ := ![𝟙 A.left, (𝟙 A : A ⟶ A)⁻¹.left]) (ε := ![1, -1]) fun U _ h => by
    rw [Fin.prod_univ_two, mul_inv_rev, inv_inv]; exact congrArg₂ (· * ·) (zpow_one _) (zpow_neg_one _)
  have pν : ∀ {T : Over S} (w : T ⟶ A) (V : Type) [CommGroup V] (h : (T.left ⟶ A.left) → V),
      ∏ i, h (w.left ≫ ![𝟙 A.left, (𝟙 A : A ⟶ A)⁻¹.left] i) ^ (![1, -1] : Fin 2 → ℤ) i = h w.left * (h w⁻¹.left)⁻¹ := fun w V _ h => by
    rw [Fin.prod_univ_two]
    exact congrArg₂ (· * ·) ((zpow_one _).trans (congrArg h (Category.comp_id _))) ((zpow_neg_one _).trans (congrArg (fun q => (h q)⁻¹)
      (by show (w ≫ (𝟙 A)⁻¹).left = _; rw [GrpObj.comp_inv, Category.comp_id])))
  have pθ : ∀ (a : T ⟶ A) (w : T ⊗ A ⟶ A) (V : Type) [CommGroup V] (h : ((T ⊗ A).left ⟶ A.left) → V),
      ∏ i, h ((lift (fst T A) w).left ≫ ![(snd T A).left, (translPt A a).left] i) ^ (![(k : ℤ), -k] : Fin 2 → ℤ) i =
        h w.left ^ k * (h (w * (fst T A ≫ a)).left ^ k)⁻¹ := fun a w V _ h => by
    rw [Fin.prod_univ_two]
    show h (lift (fst T A) w ≫ snd T A).left ^ (k : ℤ) * h (lift (fst T A) w ≫ ((fst T A ≫ a) * snd T A)).left ^ (-(k : ℤ)) = _
    rw [MonObj.comp_mul, lift_snd, lift_fst_assoc, mul_comm (fst T A ≫ a), zpow_neg, zpow_natCast, zpow_natCast]
  have gψ : ∀ w : T ⊗ A ⟶ A, GV L.L (fun _ _ h => h w.left ^ k * (h (w * (fst T A ≫ y)).left ^ k)⁻¹)
      fun Z r z J => val ψ (r ≫ (lift (fst T A) w).left) z J := fun w =>
    ⟨Fin 2, inferInstance, _, _, _, pullGen_isGen _ _ _ _ hψ (lift (fst T A) w).left, pθ y w, fun _ _ _ _ hJ => val_pull hJ _ _ _⟩
  have gν : ∀ w : T ⊗ A ⟶ A, GV L.L (fun _ _ h => h w.left * (h w⁻¹.left)⁻¹) fun Z r z J => val P (r ≫ w.left) z J := fun w =>
    ⟨Fin 2, inferInstance, _, _, _, pullGen_isGen _ _ _ _ hP w.left, pν w, fun _ _ _ _ hJ => val_pull hJ _ _ _⟩
  let s := snd T A
  let Y := fst T A ≫ y
  have iY : ∀ u : T ⊗ A ⟶ A, (u * (fst T A ≫ y))⁻¹ * (fst T A ≫ y) = u⁻¹ := fun u => by rw [mul_inv, inv_mul_cancel_right]
  obtain ⟨K₂, _, φ₂, ε₂, t₂, ht₂, p₂, v₂⟩ := (((gν s).pow k).mul ((gν (s * Y)).pow k).inv).mul (gψ (s * Y)⁻¹).inv
  obtain ⟨K₃, _, φ₃, ε₃, t₃, ht₃, p₃, v₃⟩ := (gψ s).mul ((((gν (s * Y)).pow k).mul ((gν (s * Y * Y)).pow k).inv).mul
    (gψ (s * Y * Y)⁻¹).inv)
  have YY : Y * Y = fst T A ≫ x := by rw [← MonObj.comp_mul, yy]
  obtain ⟨φ, hφ, vφ⟩ := exists_gen L.isLB (φ' := ![(snd T A).left, (translPt A x).left]) (ε' := ![(k : ℤ), -k]) (fun U _ h => by
    have e := pθ x s U h
    rw [lift_fst_snd] at e
    simp only [Over.id_left, Category.id_comp] at e
    rw [p₃, e]
    simp only [Y] at YY
    simp only [s, Y, iY]
    rw [← YY, ← _root_.mul_assoc (snd T A)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow]
    module) t₃ ht₃
  obtain ⟨K₄, _, φ₄, ε₄, t₄, ht₄, p₄, v₄⟩ := (gν s).pow k
  obtain ⟨nu, hnu', vnu⟩ := exists_gen L.isLB (φ' := ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left])
    (ε' := ![(k : ℤ), -k]) (fun U _ h => by
      rw [p₄, Fin.prod_univ_two]
      show (h s.left * (h s⁻¹.left)⁻¹) ^ k = h s.left ^ (k : ℤ) * h s⁻¹.left ^ (-(k : ℤ))
      rw [mul_pow, inv_pow, zpow_neg, zpow_natCast, zpow_natCast]) t₄ ht₄
  have l : ∀ u a : T ⊗ A ⟶ A, (lift (fst T A) u).left ≫ (lift (fst T A) a).left = (lift (fst T A) (lift (fst T A) u ≫ a)).left :=
    fun u a => by rw [← Over.comp_left, comp_lift, lift_fst]
  have core : ∀ (w : (T ⊗ A).left) I, Good L.L w I → (⟨fst T A ≫ x, fun u => val φ (lift (fst T A) u).left w I⟩ : Th _ _).Sym
      (fun u => val P u.left w I ^ k) (2 * m + 1) := fun w I hI => by
    let ν := fun u : T ⊗ A ⟶ A => val P u.left w I ^ k
    let f := fun u : T ⊗ A ⟶ A => val ψ (lift (fst T A) u).left w I
    have G₁ : IsGeo (fst T A) w I k y ⟨Y, f⟩ := ⟨rfl, Fin 2, inferInstance, _, _, ψ, hψ, fun V _ h => by
      rw [Fin.prod_univ_two]; exact congrArg₂ (· * ·) (zpow_natCast _ _) ((zpow_neg _ _).trans (congrArg _ (zpow_natCast _ _))),
      fun _ => rfl⟩
    have G₂ : IsGeo (fst T A) w I k y ⟨Y, fun u => ν u * (ν (u * Y))⁻¹ * (f (u * Y)⁻¹)⁻¹⟩ :=
      ⟨rfl, K₂, inferInstance, φ₂, ε₂, t₂, ht₂, fun V _ h => by
        rw [p₂]
        simp only [s, Y, iY]
        rw [mul_comm (fst T A ≫ y)]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_pow]
        module, fun u => by
        rw [v₂ _ _ w I hI]
        simp only [l]
        simp only [s, Y, ← Over.comp_left, MonObj.comp_mul, GrpObj.comp_inv, lift_snd, lift_fst_assoc]; rfl⟩
    have Yk : Y ^ k = 1 := by rw [← MonObj.comp_pow, yk, MonObj.comp_one]
    have Yn : Y ^ (2 * m + 1) = 1 := by rw [← MonObj.comp_pow, yn, MonObj.comp_one]
    have Gp : ∀ j, IsGeo (fst T A) w I k (y ^ (j + 1)) ((⟨Y, f⟩ : Th _ _) ^ (j + 1)) := fun j => by
      induction j with
      | zero => simpa only [zero_add, pow_one] using G₁
      | succ j ih => rw [pow_succ, pow_succ (⟨Y, f⟩ : Th _ _)]; exact ih.mul hI G₁
    have := Th.sym_half (ν := ν) (fun u => by
        have r := ratio_const hG hA L.isLB (T := T) (fun V _ h => (Fintype.prod_empty _).trans (Eq.symm ((prod_sum₂ (K := Fin 2)
          (K' := Fin 2) (U := V) _ (pν s V h) (pν s⁻¹ V h)).trans (by rw [inv_inv]; simp))))
          (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ hP s.left) (pullGen_isGen _ _ _ _ hP s⁻¹.left)) (u' := LB.oneGen L.L)
          (fun _ _ => (map_one _).trans ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm)
          (fst T A) u hI
        simp only [val_mul hI, val_pull hI, val_one, s, ← Over.comp_left, GrpObj.comp_inv, lift_snd, inv_one, _root_.mul_one,
          _root_.one_mul] at r
        simp only [ν, ← mul_pow, r])
      (Th.commute_of (isCub_cubV c hI) Yk Yk (G₁.cub hI c hG hA yk) (G₂.cub hI c hG hA yk) rfl) Yn fun u => by
        rw [(Gp (2 * m)).cub hI c hG hA (by rw [yn, one_pow]) u, Th.theta_pow_x, Yn]
        exact mul_eq_left.2 (Finset.prod_eq_one fun i _ => by rw [(isCub_cubV c hI).s01, (isCub_cubV c hI).face])
    refine (congrArg (Th.Sym ν _) (Th.ext (by exact YY) (funext fun u => Eq.symm ?_))).mp this
    show val φ (lift (fst T A) u).left w I = _
    rw [vφ _ _ w I hI, v₃ _ _ w I hI]
    simp only [l]
    simp only [s, Y, ← Over.comp_left, MonObj.comp_mul, GrpObj.comp_inv, lift_snd, lift_fst_assoc]; rfl
  refine ⟨⟨x, φ, hφ⟩, rfl, corr_of_val L.isLB fun w I hI => ?_, nu, hnu', corr_of_val L.isLB fun w I hI => ?_⟩
  · have hz := hI.mem (powφ A x (2 * m + 1)) (𝟙 _)
    have := congrArg (fun g => g.f (snd T A)) (core w I hI).pow
    simp only [Th.pow_f] at this
    rw [← Fin.prod_univ_eq_prod_range (fun j => val φ (lift (fst T A) (snd T A * (fst T A ≫ x) ^ j)).left w I)] at this
    have t : ∀ j : ℕ, 𝟙 _ ≫ (translT A (x ^ j)).left = (lift (fst T A) (snd T A * (fst T A ≫ x) ^ j)).left := fun j => by
      rw [Category.id_comp, translT, translPt, MonObj.comp_pow, mul_comm]; rfl
    refine Eq.trans ?_ (this.trans (val_one (L := L.L) (z := w) (J := I) (𝟙 (T ⊗ A).left)).symm)
    refine Eq.symm (Eq.trans (Finset.prod_congr rfl fun j _ => ?_) (map_prod _ _ _).symm)
    exact Eq.symm (((gm_res _ w _ hz _).trans (val_pull hI φ (translT A (x ^ (j : ℕ))).left (𝟙 _))).trans
      (congrArg (val φ · w I) (t j)))
  · have := (core w I hI).sym (snd T A)
    have vν : ∀ u : T ⊗ A ⟶ A, val nu (lift (fst T A) u).left w I = val P u.left w I ^ k := fun u => by
      rw [vnu _ _ w I hI, v₄ _ _ w I hI]
      simp only [s, ← Over.comp_left, lift_snd]
    have id : (𝟙 (T ⊗ A).left) = (lift (fst T A) (snd T A)).left := by rw [lift_fst_snd]; rfl
    have tr : 𝟙 _ ≫ (translT A x⁻¹).left = (lift (fst T A) (snd T A * (fst T A ≫ x)⁻¹)).left := by
      rw [Category.id_comp, translT, translPt, GrpObj.comp_inv, mul_comm]; rfl
    refine (val_mul hI _ _ _).trans (((congrArg₂ (· * ·) ((val_mul hI _ _ _).trans (congrArg₂ (· * ·) ((val_pull hI _ _ _).trans
      (congrArg (val φ · w I) tr)) ((congrArg (val nu · w I) id).trans (vν _)))) ((val_mul hI _ _ _).trans
      (congrArg₂ (· * ·) ((val_pull hI _ _ _).trans (congrArg (val φ · w I) (Category.id_comp _))) ((val_inv _ _).trans
      (congrArg (·⁻¹) ((val_pull hI _ _ _).trans ((congrArg (val nu · w I) tr).trans (vν _)))))))).trans
      (_root_.mul_assoc _ _ _).symm).trans ((mul_inv_eq_one.2 this).trans (val_one _).symm))
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
