-- Prove2me | solution 1 for GlobalTheory.SymLin.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:41:32.026716+00:00
-- url     : https://prove2.me/submissions/3969c7a3-b56d-48ec-99bd-907f6519b9cc

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_43.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricLinearisationSquareDiagonalBundle
import Theorems.hex_62.hex_34.Thm_GlobalTheory_SymLin_exists_sqrt
import Theorems.hex_38.hex_b1.Thm_GlobalTheory_SymLin_pl_pl
import Theorems.hex_79.hex_63.Thm_GlobalTheory_SymLin_pl_id
import Theorems.hex_01.hex_d2.Thm_GlobalTheory_SymLin_pl_uv
import Theorems.hex_3a.hex_9c.Thm_GlobalTheory_SymLin_rep_vals
import Theorems.hex_63.hex_9a.Thm_GlobalTheory_SymLin_Rep_form
import Theorems.hex_b2.hex_33.Thm_GlobalTheory_SymLin_Rep_mul
import Theorems.hex_94.hex_c7.Thm_GlobalTheory_SymLin_rep_uv
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_SymLin_Rep_zero
import Theorems.hex_ee.hex_b2.Thm_GlobalTheory_SymLin_Rep_down
import Theorems.hex_73.hex_e9.Thm_GlobalTheory_SymLin_uv_eq_one
import Theorems.hex_b6.hex_e9.Thm_GlobalTheory_SymLin_comp_tr
import Theorems.hex_74.hex_c5.Thm_GlobalTheory_SymLin_tr_tr
import Theorems.hex_33.hex_74.Thm_GlobalTheory_SymLin_tr_one
import Theorems.hex_1c.hex_b7.Thm_P2M_GlobalTheory_SymLin_comp_inv__2e46f1b3b018
import Theorems.hex_ba.hex_29.Thm_GlobalTheory_SymLin_tr_inv
import Theorems.hex_75.hex_ca.Thm_GlobalTheory_SymLin_cls_diag
import Theorems.hex_17.hex_7b.Thm_GlobalTheory_SymLin_core
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.SymLin
open FreeAbelianGroup
set_option maxHeartbeats 1000000
namespace GlobalTheory.SymLin
theorem _root_.solution : Out.Laws → ∀ (h k : ℕ) (o : Type) [CommRing o] (ζ : o) (R : Type) [CommRing R] [Algebra ℚ R] [IsNoetherianRing R] (β : o →+* R) (c : SiegPre h k ζ (spMap β)) (g : ℕ) (i₀ : (Multiplicative (Fin (2 * g) → ZMod 2)) →* (𝟙_ (Over (Sp R)) ⟶ c.A)), c.Principal → ∃ (R₁ : Type) (_ : CommRing R₁) (_ : Algebra R R₁), (Module.Finite R R₁ ∧ Algebra.Etale R R₁ ∧ Module.FaithfullyFlat R R₁) ∧ ∀ (A : Over (Sp R₁)) [GrpObj A] [IsCommMonObj A] (φ : A.left ⟶ c.A.left) (i : (Multiplicative (Fin (2 * g) → ZMod 2)) →* (𝟙_ (Over (Sp R₁)) ⟶ A)) (L : LB A.left), IsGrpPullback A c.A (spMap (algebraMap R R₁)) φ → (∀ a, (i a).left ≫ φ = spMap (algebraMap R R₁) ≫ (i₀ a).left) → L = lbPow (c.diag.pull φ) 2 → ∃ (u : ∀ c, LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 A.left, ((toUnit A ≫ i c) * 𝟙 A).left] ![1, -1])) (j : LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 A.left, (GrpObj.inv : A ⟶ A).left] ![1, -1])), (∀ c, (u c).IsGen) ∧ (∀ c c', LB.Gen.Corr L _ _ _ _ (u (c * c')) (LB.mulGen L _ _ _ _ (u c) (LB.pullGen L _ _ (u c') ((toUnit A ≫ i c) * 𝟙 A).left))) ∧ j.IsGen ∧ ∀ c (T : Over (Sp R₁)) (x : T ⟶ A) (z : T.left) (J), Good L z J → val (u c) x.left z J * val j ((toUnit T ≫ i c) * x).left z J = val j x.left z J * val (u c⁻¹) (x⁻¹).left z J := by
  intro hL h k o _ ζ R _ _ _ β c g i₀ hc
  have hM : c.diag.IsLB := pull_isLB c.isLB _
  obtain ⟨v, j, a, rv, rj, h₁, h₂, h₃⟩ := core hL.globalFns c.ab hM (cls_diag hL.globalFns c hc hM)
    (fun n => i₀ (bas n)) (fun n => by rw [← map_mul, mul_self_eq, map_one])
  obtain ⟨R₁, _, _, hR, hb⟩ := exists_sqrt (2 * g) R fun n =>
    Units.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.toMonoidHom (a n)
  refine ⟨R₁, inferInstance, inferInstance, hR, fun A _ _ φ i L hφ hi hLe => ?_⟩
  subst hLe
  have hb' : ∀ n, ∃ b : Γ(Sp R₁, ⊤)ˣ, b * b = pullU (spMap (algebraMap R R₁)) ⊤ (a n) := fun n => by
    obtain ⟨b, e⟩ := hb n
    have e' : (Scheme.ΓSpecIso (CommRingCat.of R₁)).inv.hom b * (Scheme.ΓSpecIso (CommRingCat.of R₁)).inv.hom b =
        (pullU (spMap (algebraMap R R₁)) ⊤ (a n)).val := by
      rw [← map_mul, ← pow_two, e]
      have := congrArg (fun q => q.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (a n).val))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R R₁)))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.hom_inv_id_apply] at this
      exact this
    have hu := isUnit_of_mul_isUnit_left (e' ▸ Units.isUnit _)
    exact ⟨hu.unit, Units.ext e'⟩
  choose b hb' using hb'
  have htr : ∀ q, (tr (i q)).left ≫ φ = φ ≫ (tr (i₀ q)).left := fun q => by
    let x₀ := pushPt hφ.1.w (𝟙 A)
    have e := hφ.2 A (toUnit A ≫ i q) (𝟙 A) (toUnit _ ≫ i₀ q) x₀ (by
      rw [Over.comp_left, Over.comp_left, Category.assoc, hi]
      exact Category.assoc _ _ _) rfl
    rw [← comp_tr, Over.comp_left] at e
    exact e.symm.trans (congrArg (· ≫ _) (Category.id_comp φ))
  have hinv : (GrpObj.inv : A ⟶ A).left ≫ φ = φ ≫ (GrpObj.inv : c.A ⟶ c.A).left := by
    have e := congrArg (fun q => q.left) (map_inv (pushHom hφ A) (𝟙 A))
    rw [← comp_inv', ← comp_inv', Category.id_comp] at e
    exact e.trans (congrArg (· ≫ _) (Category.id_comp φ))
  let ρ : Multiplicative (Fin (2 * g) → ZMod 2) →* Monoid.End (Vals c.diag A.left) :=
    { toFun := fun q => pl (tr (i q)).left
      map_one' := MonoidHom.ext fun f => by rw [map_one, tr_one]; exact pl_id f
      map_mul' := fun q q' => MonoidHom.ext fun f => by
        show _ = pl (tr (i q)).left (pl (tr (i q')).left f)
        rw [pl_pl, ← Over.comp_left, tr_tr, mul_comm q, map_mul] }
  have ρe : ∀ q f, ρ q f = pl (tr (i q)).left f := fun _ _ => rfl
  have ρφ : ∀ q (f : Vals c.diag c.A.left), pl (tr (i q)).left (pl φ f) = pl φ (pl (tr (i₀ q)).left f) := fun q f => by rw [pl_pl, pl_pl, htr]
  have ρb : ∀ (x : A ⟶ A) (f : Vals c.diag (Sp R₁)), pl x.left (pl A.hom f) = pl A.hom f := fun x f => by
    rw [pl_pl, Over.w]
  have iφ : ∀ f : Vals c.diag c.A.left, pl (GrpObj.inv : A ⟶ A).left (pl φ f) =
      pl φ (pl (GrpObj.inv : c.A ⟶ c.A).left f) := fun f => by rw [pl_pl, pl_pl, hinv]
  have ii : ∀ q, i q * i q = 1 := fun q => by rw [← map_mul, mul_self_eq, map_one]
  obtain ⟨u, hu, hu'⟩ := exists_cocycle ρ (fun q f =>
      Rep c.diag (of φ + of φ - of ((tr (i q)).left ≫ φ) - of ((tr (i q)).left ≫ φ)) f ∧
      f * ρ q (pl φ j) = pl φ j * pl (GrpObj.inv : A ⟶ A).left f)
    ⟨(map_one (uv c.diag A.left) ▸ rep_uv 1).form (by rw [map_one, tr_one, Over.id_left, Category.id_comp]; abel),
      by simp⟩
    (fun q q' f f' hf hf' => ⟨(hf.1.mul (hf'.1.pull (tr (i q)).left)).form (by
        simp only [map_add, map_sub, map_of_apply]
        rw [← Category.assoc, ← Over.comp_left, tr_tr, mul_comm q, map_mul]; abel), by
      have e : pl (GrpObj.inv : A ⟶ A).left (ρ q f') = ρ q (pl (GrpObj.inv : A ⟶ A).left f') := by
        rw [ρe, ρe, pl_pl, pl_pl, ← Over.comp_left, ← Over.comp_left, tr_inv (ii q)]
      rw [map_mul ρ, Monoid.End.coe_mul, Function.comp_apply, _root_.mul_assoc, ← map_mul, hf'.2, map_mul, ← _root_.mul_assoc, hf.2,
        map_mul, e, _root_.mul_assoc]⟩)
    (fun n => pl φ (v n) * pl A.hom (uv _ _ (b n)⁻¹))
    (fun n => ⟨(((rv n).pull φ).mul ((rep_uv _).pull A.hom)).form (by
        simp only [map_add, map_sub, map_of_apply, map_zero, htr, Category.comp_id, add_zero]), by
      rw [ρe, ρφ, map_mul, ρb, iφ, mul_right_comm, ← map_mul, h₃, map_mul, _root_.mul_assoc]⟩)
    (fun n => by
      rw [ρe, map_mul, ρb, ρφ, _root_.mul_mul_mul_comm, ← map_mul, h₁, pl_pl, hφ.1.w, ← pl_pl, pl_uv (spMap _), ← hb',
        ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← mul_inv, mul_inv_cancel, map_one, map_one])
    (fun n m => by
      rw [ρe, ρe, map_mul, map_mul, ρb, ρb, ρφ, ρφ, _root_.mul_mul_mul_comm, ← map_mul (pl φ), h₂, map_mul (pl φ)]
      ac_rfl)
  have hM' : (c.diag.pull φ).IsLB := pull_isLB hM φ
  have hL' : (lbPow (c.diag.pull φ) 2).IsLB := LB.isLB_linComb hM' _ _
  let D : Vals (lbPow (c.diag.pull φ) 2) A.left →* Vals c.diag A.left :=
    (dn c.diag φ 1 A.left).comp (dn (c.diag.pull φ) (𝟙 _) ((2 : ℕ) : ℤ) A.left)
  have Dpl : ∀ (x : A.left ⟶ A.left) f, D (pl x f) = pl x (D f) := fun _ _ => rfl
  have Dinj : ∀ {E} {f f'}, Rep (lbPow (c.diag.pull φ) 2) E f → Rep (lbPow (c.diag.pull φ) 2) E f' → D f = D f' →
      f = f' := fun {E f f'} hf hf' e => by
    obtain ⟨a, ha⟩ := ((hf.mul hf'.inv).form (add_neg_cancel _)).zero hL'
    have : uv c.diag A.left a = 1 := by
      have := congrArg D ha
      rw [map_mul, map_inv, e, mul_inv_cancel] at this
      exact this.symm
    exact mul_inv_eq_one.1 (ha.trans (uv_eq_one hM _ this))
  have down : ∀ (x : A.left ⟶ A.left) f, Rep c.diag (of φ + of φ - of (x ≫ φ) - of (x ≫ φ)) f →
      ∃ t : LB.Gen (LB.LinComb (lbPow (c.diag.pull φ) 2) (K := Fin 2) ![𝟙 A.left, x] ![1, -1]), t.IsGen ∧
        D (vals t) = f := fun x f hf => by
    obtain ⟨t, ht, e⟩ := Rep.down hM φ 1 (K := Fin 2) ![𝟙 A.left, x] ![2, -2] (hf.form (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Category.id_comp]; module))
    obtain ⟨t', ht', e'⟩ := Rep.down hM' (𝟙 _) ((2 : ℕ) : ℤ) (K := Fin 2) ![𝟙 A.left, x] ![1, -1] ((rep_vals ht).form (by
      simp [Fin.sum_univ_two]))
    exact ⟨t', ht', (congrArg _ e').trans e⟩
  choose U hU eU using fun q => down _ _ (hu q).1
  obtain ⟨J₀, hJ₀, eJ⟩ := down (GrpObj.inv : A ⟶ A).left (pl φ j) ((rj.pull φ).form (by
    simp only [map_add, map_sub, map_of_apply, hinv, Category.comp_id]))
  have r₂ : ∀ {x : A.left ⟶ A.left} {t : LB.Gen (LB.LinComb (lbPow (c.diag.pull φ) 2) (K := Fin 2) ![𝟙 A.left, x] ![1, -1])},
      t.IsGen → ∀ y : A.left ⟶ A.left, Rep _ (of y - of (y ≫ x)) (pl y (vals t)) := fun ht y =>
    ((rep_vals ht).pull y).form (by simp [Fin.sum_univ_two, sub_eq_add_neg])
  have r₁ := fun q => pl_id (M := lbPow (c.diag.pull φ) 2) _ ▸ r₂ (hU q) (𝟙 _)
  have r₃ := pl_id (M := lbPow (c.diag.pull φ) 2) _ ▸ r₂ hJ₀ (𝟙 _)
  simp only [Category.id_comp] at r₁ r₃
  refine ⟨U, J₀, hU, fun q q' => corr_of_val hL' fun y J hJ => ?_, hJ₀, fun q T x z J hJ => ?_⟩
  · have e := Dinj (r₁ (q * q')) (((r₁ q).mul (r₂ (hU q') (tr (i q)).left)).form (by
      rw [← Over.comp_left, tr_tr, mul_comm q, map_mul]; abel)) (by rw [map_mul D, Dpl, eU, eU, eU, hu', ρe])
    rw [val_mul hJ, val_pull hJ]
    exact congrFun (congrFun (congrFun (congrFun e _) (𝟙 _)) y) ⟨J, hJ⟩
  · have e := Dinj ((r₁ q).mul (r₂ hJ₀ (tr (i q)).left)) ((r₃.mul (r₂ (hU q) (GrpObj.inv : A ⟶ A).left)).form (by
      rw [← Over.comp_left, ← Over.comp_left, tr_inv (ii q)]; abel)) (by
        rw [map_mul D, map_mul D, Dpl, Dpl, eU, eJ, ← ρe, (hu q).2])
    rw [inv_eq_of_mul_eq_one_right (mul_self_eq q), ← comp_tr x (i q), ← comp_inv' x, Over.comp_left, Over.comp_left]
    exact congrFun (congrFun (congrFun (congrFun e _) x.left) z) ⟨J, hJ⟩
end GlobalTheory.SymLin
