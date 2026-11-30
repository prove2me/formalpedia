-- Prove2me | solution 1 for GlobalTheory.formPoly_bundles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:08:07.140822+00:00
-- url     : https://prove2.me/submissions/1f856a6c-9477-4c66-bdcb-7a4f5ea4d171

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_7c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLbHermitian
import Definitions.hex_fd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarisationFormIntPolynomialBundles
import Theorems.hex_24.hex_f0.Thm_GlobalTheory_FormPoly_exists_ev
import Theorems.hex_f7.hex_7a.Thm_GlobalTheory_FormPoly_ev_isMonHom
import Theorems.hex_da.hex_59.Thm_GlobalTheory_FormPoly_ev_mul
import Theorems.hex_50.hex_87.Thm_GlobalTheory_FormPoly_ev_X
import Theorems.hex_fb.hex_49.Thm_GlobalTheory_FormPoly_lam_ev_adj
import Theorems.hex_53.hex_3b.Thm_GlobalTheory_FormPoly_pull_one
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_df.hex_93.Thm_GlobalTheory_CechPic_lam_comm
import Theorems.hex_7c.hex_8f.Thm_GlobalTheory_CechPic_lam_one_right
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_2f.hex_d7.Thm_GlobalTheory_HermTensorLB_lam_lam
import Theorems.hex_58.hex_17.Thm_GlobalTheory_HermTensorLB_lam_mul_right
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_19.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_DVR_eq_top_of_closedPoint_mem
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
namespace GlobalTheory.FormPoly
open GlobalTheory.CechPic Polynomial
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
section Ev
variable {s : A ⟶ A} [IsMonHom s] {ev : ℤ[X] → (A ⟶ A)} (h1 : ev 1 = 𝟙 A)
  (hadd : ∀ F G, ev (F + G) = ev F * ev G) (hX : ∀ F, ev (X * F) = ev F ≫ s)
include h1 hadd hX
end Ev
variable {L : LB A.left} (hL : L.IsLB) (hΘ : ∃ t : LB.Gen (Theta A L), t.IsGen)
private theorem isLB_cube_lemma {S : Scheme.{0}} {A T : Over S} [GrpObj A] {n : ℕ} (x : Fin n → (T ⟶ A))
    {N : LB A.left} (hN : N.IsLB) : (cubeLB A x N).IsLB :=
  ReciprocityTheory.ChartRestriction.G.DVR.linComb_isLB _ hN _ _
private theorem lam_id_lemma_2 {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A] [IsCommMonObj A] (c : Pic A.left)
    (hadd : ∀ x y z : A ⟶ A, lam c x (y * z) = lam c x y + lam c x z) :
    lam c (𝟙 A) (𝟙 A) = c + pull (GrpObj.inv : A ⟶ A).left c := by
  have e := hadd (𝟙 A) (𝟙 A) (𝟙 A)⁻¹
  rw [_root_.mul_inv_cancel, lam_one_right] at e
  have e2 : lam c (𝟙 A) (𝟙 A)⁻¹ = -c - pull (GrpObj.inv : A ⟶ A).left c := by
    unfold lam
    rw [_root_.mul_inv_cancel, pull_one, ← GrpObj.inv_eq_inv, Over.id_left, pull_id]
    abel
  rw [e2, eq_comm, add_eq_zero_iff_eq_neg] at e
  rw [e]
  abel
private theorem pull_inv_lemma_3 {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A] {L : LB A.left} (hL : L.IsLB)
    (h : Out.Sym A L) : pull (GrpObj.inv : A ⟶ A).left (cls L hL) = cls L hL := by
  obtain ⟨U, hU, t, ht⟩ := h (IsLocalRing.closedPoint K)
  have hV : A.hom ⁻¹ᵁ U = ⊤ := by
    rw [ReciprocityTheory.ChartRestriction.G.DVR.eq_top_of_closedPoint_mem U hU]
    simp
  have h0 := (cls_eq_zero_iff (ReciprocityTheory.ChartRestriction.G.DVR.linComb_isLB _ hL _ _)).2 ⟨t, ht⟩
  rw [cls_linComb hL, Fin.sum_univ_two] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
    ← sub_eq_add_neg, sub_eq_zero, pull_comp] at h0
  have hf : (A.left.topIso.inv ≫ (A.left.isoOfEq hV.symm).hom) ≫ (A.hom ⁻¹ᵁ U).ι = 𝟙 A.left := by
    rw [Category.assoc, Scheme.isoOfEq_hom_ι, Scheme.toIso_inv_ι]
  have e := congrArg (pull (A.left.topIso.inv ≫ (A.left.isoOfEq hV.symm).hom)) h0
  rw [← pull_comp _ (A.hom ⁻¹ᵁ U).ι, ← pull_comp _ (A.hom ⁻¹ᵁ U).ι, hf, pull_id, pull_id] at e
  exact e
end GlobalTheory.FormPoly
namespace GlobalTheory
open GlobalTheory.CechPic GlobalTheory.FormPoly
end GlobalTheory
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory
open GlobalTheory.CechPic GlobalTheory.FormPoly
namespace GlobalTheory
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (M : LB P.A.left) (s : P.A ⟶ P.A), M.IsLB → FormIs P M s → (∃ ev : Polynomial ℤ → (P.A ⟶ P.A), ev 1 = 𝟙 P.A ∧ (∀ F G, ev (F + G) = ev F * ev G) ∧ ∀ F, ev (Polynomial.X * F) = ev F ≫ s) ∧ ∀ (ev : Polynomial ℤ → (P.A ⟶ P.A)), ev 1 = 𝟙 P.A → (∀ F G, ev (F + G) = ev F * ev G) → (∀ F, ev (Polynomial.X * F) = ev F ≫ s) → (∀ F, IsMonHom (ev F)) ∧ (∀ F G, ev (F * G) = ev F ≫ ev G) ∧ (∀ F, FormIs P (cubeLB P.A ![𝟙 P.A, ev (F)] P.L) (ev (2 * F))) ∧ (∀ F G, LBIso (cubeLB P.A ![𝟙 P.A, ev (G ^ 2 * F)] P.L) ((cubeLB P.A ![𝟙 P.A, ev (F)] P.L).pull (ev G).left)) ∧ (∀ F G, LBIso (LB.div (cubeLB P.A ![𝟙 P.A, ev (F + G)] P.L) (cubeLB P.A ![𝟙 P.A, ev (F)] P.L)) (cubeLB P.A ![𝟙 P.A, ev (G)] P.L)) ∧ LBIso (cubeLB P.A ![𝟙 P.A, ev (1)] P.L) (lbPow P.L 2) ∧ (SymB M → LBIso (cubeLB P.A ![𝟙 P.A, ev (Polynomial.X)] P.L) (lbPow M 2)) := by
  intro laws _ K _ _ P M s hM hF
  obtain ⟨hsM, hFi⟩ := hF
  have hΘ : ∃ t : LB.Gen (Theta P.A P.L), t.IsGen := by
    obtain ⟨r, hr⟩ := P.rigid
    obtain ⟨cs⟩ := (laws.cube (Sp K) P { L := P.L, rig := r, isLB := P.isLB, rigGen := hr } rfl).1
    exact ⟨cs.t, cs.isGen⟩
  have hc : ∀ {T : Over (Sp K)} (x y : T ⟶ P.A) (N : LB P.A.left) (hN : N.IsLB),
      cls (cubeLB P.A ![x, y] N) (isLB_cube_lemma _ hN) = lam (cls N hN) x y :=
    fun x y N hN => cls_cube_two hN x y _
  have eF : lam (cls M hM) (fst P.A P.A) (snd P.A P.A) =
      lam (cls P.L P.isLB) (fst P.A P.A) (snd P.A P.A ≫ s) := by
    rw [← hc _ _ M hM, ← hc _ _ P.L P.isLB]
    exact (cls_eq_iff (isLB_cube_lemma _ hM) (isLB_cube_lemma _ P.isLB)).2 hFi
  have eF' : ∀ {T : Over (Sp K)} (x y : T ⟶ P.A), lam (cls M hM) x y = lam (cls P.L P.isLB) x (y ≫ s) := by
    intro T x y
    have e := congrArg (pull (lift x y).left) eF
    rwa [pull_lam, pull_lam, lift_fst, lift_snd, lift_snd_assoc] at e
  have hsa : ∀ (T : Over (Sp K)) (x y : T ⟶ P.A),
      lam (cls P.L P.isLB) (x ≫ s) y = lam (cls P.L P.isLB) x (y ≫ s) := by
    intro T x y
    rw [lam_comm (cls P.L P.isLB) (x ≫ s) y, ← eF' y x, lam_comm (cls M hM) y x, eF' x y]
  have hMadd : ∀ x y z : P.A ⟶ P.A,
      lam (cls M hM) x (y * z) = lam (cls M hM) x y + lam (cls M hM) x z := by
    intro x y z
    rw [eF', eF', eF', MonObj.mul_comp, GlobalTheory.HermTensorLB.lam_mul_right P.isLB hΘ]
  have hι := pull_inv_lemma_3 P.isLB P.sym
  refine ⟨exists_ev s, fun ev h1 hadd hX => ?_⟩
  have adj : ∀ (F : Polynomial ℤ) (T : Over (Sp K)) (x y : T ⟶ P.A),
      lam (cls P.L P.isLB) (x ≫ ev F) y = lam (cls P.L P.isLB) x (y ≫ ev F) :=
    fun F T => lam_ev_adj P.isLB hΘ h1 hadd hX (hsa T) F
  refine ⟨ev_isMonHom h1 hadd hX, ev_mul h1 hadd hX, ?_, ?_, ?_, ?_, ?_⟩
  · intro F
    have := ev_isMonHom h1 hadd hX F
    unfold FormIs
    refine ⟨ev_isMonHom h1 hadd hX (2 * F), ?_⟩
    show LBIso (cubeLB P.A ![fst P.A P.A, snd P.A P.A] (cubeLB P.A ![𝟙 P.A, ev F] P.L)) _
    rw [← cls_eq_iff (isLB_cube_lemma _ (isLB_cube_lemma _ P.isLB)) (isLB_cube_lemma _ P.isLB), hc, hc, hc,
      GlobalTheory.HermTensorLB.lam_lam P.isLB hΘ, two_mul, hadd, MonObj.comp_mul,
      GlobalTheory.HermTensorLB.lam_mul_right P.isLB hΘ, Category.comp_id, Category.comp_id,
      lam_comm (cls P.L P.isLB) (snd P.A P.A), adj]
    all_goals first | exact P.isLB | exact isLB_cube_lemma _ P.isLB
  · intro F G
    rw [← cls_eq_iff (isLB_cube_lemma _ P.isLB) (pull_isLB (isLB_cube_lemma _ P.isLB) _),
      cls_pull (isLB_cube_lemma _ P.isLB), hc, hc, pull_lam, Category.comp_id]
    have e := adj G P.A (𝟙 P.A) (ev G ≫ ev F)
    rw [Category.id_comp] at e
    rw [e, show G ^ 2 * F = G * F * G by ring, ev_mul h1 hadd hX, ev_mul h1 hadd hX, Category.assoc]
    all_goals exact P.isLB
  · intro F G
    rw [← cls_eq_iff (LB.isLB_div (isLB_cube_lemma _ P.isLB) (isLB_cube_lemma _ P.isLB)) (isLB_cube_lemma _ P.isLB),
      cls_div (isLB_cube_lemma _ P.isLB) (isLB_cube_lemma _ P.isLB), hc, hc, hc, hadd,
      GlobalTheory.HermTensorLB.lam_mul_right P.isLB hΘ, add_sub_cancel_left]
    all_goals exact P.isLB
  · rw [← cls_eq_iff (isLB_cube_lemma _ P.isLB) (ReciprocityTheory.ChartRestriction.G.DVR.linComb_isLB _ P.isLB _ _), hc,
      cls_lbPow P.isLB, h1, lam_id_lemma_2 _ (fun x y z => GlobalTheory.HermTensorLB.lam_mul_right P.isLB hΘ x y z), hι,
      two_nsmul]
    all_goals exact P.isLB
  · intro hsym
    have hιM : pull (GrpObj.inv : P.A ⟶ P.A).left (cls M hM) = cls M hM := by
      rw [← cls_pull hM _ (pull_isLB hM _)]
      exact ((cls_eq_iff hM (pull_isLB hM _)).2 hsym).symm
    have e := eF' (𝟙 P.A) (𝟙 P.A)
    rw [Category.id_comp] at e
    rw [← cls_eq_iff (isLB_cube_lemma _ P.isLB) (ReciprocityTheory.ChartRestriction.G.DVR.linComb_isLB _ hM _ _), hc, cls_lbPow hM,
      ev_X h1 hX, ← e, lam_id_lemma_2 _ hMadd, hιM, two_nsmul]
    all_goals exact P.isLB
end GlobalTheory
