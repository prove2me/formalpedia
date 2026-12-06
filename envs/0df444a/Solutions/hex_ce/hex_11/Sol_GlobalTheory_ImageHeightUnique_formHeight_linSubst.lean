-- Prove2me | solution 1 for GlobalTheory.ImageHeightUnique.formHeight_linSubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:46:32.895594+00:00
-- url     : https://prove2.me/submissions/97ed205c-ed54-4e40-9b58-49e3ebe4275f

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_4d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsImageHeightUnique
import Theorems.hex_87.hex_b5.Thm_GlobalTheory_ImageHeightUnique_map_linSubst
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d0.hex_e7.Thm_GlobalTheory_HeightUnique_linSubst_linSubst
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_QCoh_mem_support_iff
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_94.hex_4d.Thm_GlobalTheory_SphereMeanFrame_blockSphereMean_eq_of_frameNorm_eq
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


section
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField Module GlobalTheory.ChowHt GlobalTheory.CompHt
namespace GlobalTheory.ImageHeightUnique
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] {N : ℕ}
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] {N : ℕ} in
private theorem exists_integral_matrix_toMatrix_mul_eq_of_isFrame {Nm : (K →+* ℂ) → V → ℝ} {L : Submodule (𝓞 K) V}
    {n n' : ℕ} {b b' : Basis (Fin N) K V} {w : Matrix (Fin N) (Fin n) K}
    {w' : Matrix (Fin N) (Fin n') K} {A A' : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (h : _root_.GlobalTheory.CompHt.IsFrame Nm L b w A) (h' : _root_.GlobalTheory.CompHt.IsFrame Nm L b' w' A') :
    ∃ U : Matrix (Fin n) (Fin n') (𝓞 K), b.toMatrix b' * w' = w * U.map ((↑) : 𝓞 K → K) := by
  have hL := h.span
  have hL' := h'.span
  have hmem : ∀ k : Fin n', (∑ j, w' j k • b' j) ∈
      Submodule.span (𝓞 K) (Set.range fun i ↦ ∑ j, w j i • b j) := by
    intro k
    rw [hL, ← hL']
    exact Submodule.subset_span ⟨k, rfl⟩
  choose c hc using fun k => (Submodule.mem_span_range_iff_exists_fun (𝓞 K)).1 (hmem k)
  refine ⟨Matrix.of fun i k => c k i, ?_⟩
  ext j k
  have hk := congr_arg (fun x => b.repr x j) (hc k)
  simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hk
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Basis.toMatrix_apply]
  rw [show (∑ x, (b.repr (b' x)) j * w' x k) = ∑ x, w' x k * (b.repr (b' x)) j from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, ← hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← IsScalarTower.algebraMap_smul K (c k i), map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp [map_sum, Finsupp.single_apply, mul_comm]
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem gaussAbs_le_of_forall_coeff_le {ι : Type} {v : FinitePlace K} {p : MvPolynomial ι K}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ s, v (coeff s p) ≤ c) : _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v p ≤ c := by
  unfold _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs
  rw [← Real.coe_toNNReal c hc, NNReal.coe_le_coe]
  exact Finset.sup_le fun s _ => Real.toNNReal_le_toNNReal (h s)
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem finitePlace_finset_sum_le_of_forall_le {α : Type} (v : FinitePlace K) (t : Finset α) (g : α → K)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ t, v (g x) ≤ c) : v (∑ x ∈ t, g x) ≤ c := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hc
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a t)) ?_)
    exact ih fun x hx => h x (Finset.mem_insert_of_mem hx)
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem gaussAbs_nonneg' {ι : Type} (v : FinitePlace K) (p : MvPolynomial ι K) :
    0 ≤ _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v p := by
  unfold _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs
  exact NNReal.coe_nonneg _
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem finitePlace_coeff_le_gaussAbs {ι : Type} (v : FinitePlace K) (p : MvPolynomial ι K)
    (s : ι →₀ ℕ) : v (coeff s p) ≤ _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v p := by
  by_cases h : coeff s p = 0
  · rw [h, map_zero]; exact gaussAbs_nonneg' v p
  unfold _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs
  have hs := Finset.le_sup (f := fun s => (v (coeff s p)).toNNReal) (mem_support_iff.2 h)
  calc v (coeff s p) = ((v (coeff s p)).toNNReal : ℝ) :=
        (Real.coe_toNNReal _ (apply_nonneg v _)).symm
    _ ≤ _ := NNReal.coe_le_coe.2 hs
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem gaussAbs_finset_sum_le_of_forall_le {ι α : Type} (v : FinitePlace K) (t : Finset α)
    (F : α → MvPolynomial ι K) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ t, _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (F x) ≤ c) :
    _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (∑ x ∈ t, F x) ≤ c := by
  refine gaussAbs_le_of_forall_coeff_le hc fun s => ?_
  rw [coeff_sum]
  exact finitePlace_finset_sum_le_of_forall_le v t _ hc fun x hx => (finitePlace_coeff_le_gaussAbs v _ s).trans (h x hx)
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem gaussAbs_C_mul_le' {ι : Type} (v : FinitePlace K) (c : K) (p : MvPolynomial ι K) :
    _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (C c * p) ≤ v c * _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v p := by
  refine gaussAbs_le_of_forall_coeff_le (mul_nonneg (apply_nonneg v c) (gaussAbs_nonneg' v p)) fun s => ?_
  rw [coeff_C_mul, map_mul]
  exact mul_le_mul_of_nonneg_left (finitePlace_coeff_le_gaussAbs v p s) (apply_nonneg v c)
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem gaussAbs_one_le_one {ι : Type} (v : FinitePlace K) :
    _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (1 : MvPolynomial ι K) ≤ 1 := by
  classical
  refine gaussAbs_le_of_forall_coeff_le zero_le_one fun s => ?_
  rw [coeff_one]
  split_ifs <;> simp
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem gaussAbs_mul_le' {ι : Type} (v : FinitePlace K) (p q : MvPolynomial ι K) :
    _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (p * q) ≤ _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v p * _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v q := by
  classical
  refine gaussAbs_le_of_forall_coeff_le (mul_nonneg (gaussAbs_nonneg' v p) (gaussAbs_nonneg' v q))
    fun s => ?_
  rw [coeff_mul]
  refine finitePlace_finset_sum_le_of_forall_le v _ _ (mul_nonneg (gaussAbs_nonneg' v p) (gaussAbs_nonneg' v q))
    fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul (finitePlace_coeff_le_gaussAbs v p _) (finitePlace_coeff_le_gaussAbs v q _)
    (apply_nonneg v _) (gaussAbs_nonneg' v p)
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem gaussAbs_finset_prod_le_one_of_forall_le_one {ι α : Type} (v : FinitePlace K) (t : Finset α)
    (F : α → MvPolynomial ι K) (h : ∀ x ∈ t, _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (F x) ≤ 1) :
    _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (∏ x ∈ t, F x) ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using gaussAbs_one_le_one v
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    refine (gaussAbs_mul_le' v _ _).trans ?_
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith [gaussAbs_nonneg' v (F a), gaussAbs_nonneg' v (∏ x ∈ t, F x)]
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem gaussAbs_pow_le_one_of_le_one {ι : Type} (v : FinitePlace K) (p : MvPolynomial ι K)
    (hp : _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v p ≤ 1) (n : ℕ) : _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (p ^ n) ≤ 1 := by
  simpa using gaussAbs_finset_prod_le_one_of_forall_le_one v (Finset.range n) (fun _ => p) (fun _ _ => hp)
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem gaussAbs_aeval_le_of_gaussAbs_le_one {ι κ : Type} (v : FinitePlace K) (ψ : ι → MvPolynomial κ K)
    (hψ : ∀ i, _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (ψ i) ≤ 1) (g : MvPolynomial ι K) :
    _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (aeval ψ g) ≤ _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v g := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine gaussAbs_finset_sum_le_of_forall_le v _ _ (gaussAbs_nonneg' v g) fun s _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (gaussAbs_C_mul_le' v _ _).trans ?_
  have hprod : _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (s.prod fun i k => ψ i ^ k) ≤ 1 :=
    gaussAbs_finset_prod_le_one_of_forall_le_one v _ _ fun i _ => gaussAbs_pow_le_one_of_le_one v _ (hψ i) _
  calc v (coeff s g) * _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (s.prod fun i k => ψ i ^ k) ≤ v (coeff s g) * 1 :=
        mul_le_mul_of_nonneg_left hprod (apply_nonneg v _)
    _ ≤ _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v g := by rw [mul_one]; exact finitePlace_coeff_le_gaussAbs v g s
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem finitePlace_coe_ringOfIntegers_le_one (v : FinitePlace K) (x : 𝓞 K) : v (x : K) ≤ 1 := by
  obtain ⟨P, hP⟩ := v.2
  have h := FinitePlace.norm_le_one K P x
  have : v (x : K) = place (FinitePlace.embedding P) (x : K) := by rw [hP]; rfl
  rw [this]
  exact h
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem gaussAbs_X_le_one {ι : Type} (v : FinitePlace K) (i : ι) :
    _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (X i : MvPolynomial ι K) ≤ 1 := by
  classical
  refine gaussAbs_le_of_forall_coeff_le zero_le_one fun s => ?_
  rw [coeff_X']
  split_ifs <;> simp
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K : Type} [Field K] [NumberField K] in
private theorem gaussAbs_linSubst_integral_matrix_le {B N n : ℕ} (v : FinitePlace K)
    (U : Matrix (Fin N) (Fin n) (𝓞 K)) (g : MvPolynomial (Fin B × Fin N) K) :
    _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (_root_.GlobalTheory.ChowHt.linSubst (U.map ((↑) : 𝓞 K → K)) g) ≤ _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v g := by
  unfold _root_.GlobalTheory.ChowHt.linSubst
  refine gaussAbs_aeval_le_of_gaussAbs_le_one v _ (fun p => ?_) g
  refine gaussAbs_finset_sum_le_of_forall_le v _ _ zero_le_one fun k _ => ?_
  refine (gaussAbs_C_mul_le' v _ _).trans ?_
  have h1 : v (U.map ((↑) : 𝓞 K → K) p.2 k) ≤ 1 := finitePlace_coe_ringOfIntegers_le_one v _
  have h2 := gaussAbs_X_le_one (K := K) v (p.1, k)
  nlinarith [apply_nonneg v (U.map ((↑) : 𝓞 K → K) p.2 k), gaussAbs_nonneg' v (X (p.1, k) : MvPolynomial (Fin B × Fin n) K)]
set_option autoImplicit false in
open MvPolynomial NumberField Module in
open scoped Matrix in
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] {N : ℕ} in
private theorem frameNorm_toMatrix_map_mul_eq_of_isFrame {Nm : (K →+* ℂ) → V → ℝ} {L : Submodule (𝓞 K) V}
    {n n' : ℕ} {b b' : Basis (Fin N) K V} {w : Matrix (Fin N) (Fin n) K}
    {w' : Matrix (Fin N) (Fin n') K} {A A' : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (h : _root_.GlobalTheory.CompHt.IsFrame Nm L b w A) (h' : _root_.GlobalTheory.CompHt.IsFrame Nm L b' w' A')
    (σ : K →+* ℂ) (z : Fin N → ℂ) :
    _root_.GlobalTheory.ChowHt.frameNorm ((b.toMatrix b').map σ * A' σ) z = _root_.GlobalTheory.ChowHt.frameNorm (A σ) z := by
  set P := b.toMatrix b' with hP
  have hflip : P * b'.toMatrix b = 1 := Basis.toMatrix_mul_toMatrix_flip b b'
  have hdetP : P.det ≠ 0 := by
    intro h0
    have h1 := congr_arg Matrix.det hflip
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdetPσ : (P.map σ).det ≠ 0 := by
    rw [show (P.map σ).det = σ P.det from (RingHom.map_det σ _).symm]
    exact (map_ne_zero σ).2 hdetP

  have hA : ∀ y : Fin N → K, _root_.GlobalTheory.ChowHt.frameNorm (A' σ) (fun j => σ (y j)) =
      _root_.GlobalTheory.ChowHt.frameNorm (A σ) (fun j => σ ((P *ᵥ y) j)) := by
    intro y
    have h1 := h'.norm σ (b'.equivFun.symm y)
    have h2 := h.norm σ (b'.equivFun.symm y)
    have r1 : ⇑(b'.repr (b'.equivFun.symm y)) = y := by
      rw [← Basis.equivFun_apply]; exact b'.equivFun.apply_symm_apply y
    have r2 : ⇑(b.repr (b'.equivFun.symm y)) = P *ᵥ y := by
      have t := Basis.toMatrix_mulVec_repr b' b (b'.equivFun.symm y)
      rw [r1] at t
      rw [hP]; exact t.symm
    rw [r1] at h1
    rw [r2] at h2
    rw [h1, h2]
  have hB : ∀ u : Fin N → ℂ, _root_.GlobalTheory.ChowHt.frameNorm (P.map σ * A' σ) (P.map σ *ᵥ u) =
      _root_.GlobalTheory.ChowHt.frameNorm (A' σ) u := by
    intro u
    unfold _root_.GlobalTheory.ChowHt.frameNorm
    rw [Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetPσ), Matrix.mul_one]
  have hmap : ∀ y : Fin N → K, (fun j => σ ((P *ᵥ y) j)) = P.map σ *ᵥ fun j => σ (y j) := by
    intro y; funext j; exact RingHom.map_mulVec σ P y j
  have hK : ∀ y : Fin N → K, _root_.GlobalTheory.ChowHt.frameNorm (P.map σ * A' σ) (fun j => σ (y j)) =
      _root_.GlobalTheory.ChowHt.frameNorm (A σ) (fun j => σ (y j)) := by
    intro y
    have hy : P *ᵥ (P⁻¹ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetP),
        Matrix.one_mulVec]
    rw [← hy, hmap, hB, hA, hy, ← hmap, hy]

  set G₁ := (P.map σ * A' σ)⁻¹
  set G₂ := (A σ)⁻¹
  set H := G₁ᴴ * G₁ - G₂ᴴ * G₂ with hH
  have hsq : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ),
      _root_.GlobalTheory.ChowHt.frameNorm M x ^ 2 = (star x ⬝ᵥ ((M⁻¹)ᴴ * M⁻¹) *ᵥ x).re := by
    intro M x
    unfold _root_.GlobalTheory.ChowHt.frameNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, dotProduct]
    simp [Complex.re_sum, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, mul_comm]
  have hdiff : ∀ x : Fin N → ℂ, (star x ⬝ᵥ H *ᵥ x).re =
      _root_.GlobalTheory.ChowHt.frameNorm (P.map σ * A' σ) x ^ 2 - _root_.GlobalTheory.ChowHt.frameNorm (A σ) x ^ 2 := by
    intro x
    rw [hsq, hsq, hH, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  have hpair : ∀ (j k : Fin N) (c : ℂ), (star (Pi.single j 1 + c • Pi.single k 1 : Fin N → ℂ) ⬝ᵥ
      H *ᵥ (Pi.single j 1 + c • Pi.single k 1)).re =
      (H j j).re + 2 * (c * H j k).re + Complex.normSq c * (H k k).re := by
    intro j k c
    have hherm : H k j = star (H j k) := by
      rw [hH]
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    have e : star (Pi.single j 1 + c • Pi.single k 1 : Fin N → ℂ) ⬝ᵥ H *ᵥ (Pi.single j 1 + c • Pi.single k 1) =
        H j j + star c * H k j + c * H j k + star c * c * H k k := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, Pi.star_single]
      ring
    rw [e, hherm]
    simp [Complex.mul_re, Complex.normSq_apply]
    ring
  have hzeroK : ∀ y : Fin N → K, (star (fun j => σ (y j)) ⬝ᵥ H *ᵥ fun j => σ (y j)).re = 0 := by
    intro y
    rw [hdiff, hK, sub_self]
  have hdiag : ∀ j, (H j j).re = 0 := by
    intro j
    have := hzeroK (Pi.single j 1)
    have e : (fun i => σ ((Pi.single j 1 : Fin N → K) i)) = (Pi.single j 1 + (0 : ℂ) • Pi.single j 1 : Fin N → ℂ) := by
      funext i; by_cases hi : i = j <;> simp [hi, Pi.single_apply]
    rw [e, hpair] at this
    simpa using this
  have hre : ∀ (j k : Fin N) (a : K), (σ a * H j k).re = 0 := by
    intro j k a
    have := hzeroK (Pi.single j 1 + a • Pi.single k 1)
    have e : (fun i => σ ((Pi.single j 1 + a • Pi.single k 1 : Fin N → K) i)) =
        (Pi.single j 1 + σ a • Pi.single k 1 : Fin N → ℂ) := by
      funext i; simp [Pi.single_apply]; split_ifs <;> simp
    rw [e, hpair, hdiag, hdiag] at this
    linarith
  have hHz : H = 0 := by
    ext j k
    have h1 : (H j k).re = 0 := by simpa using hre j k 1
    by_cases hreal : ∃ a : K, (σ a).im ≠ 0
    · obtain ⟨a, ha⟩ := hreal
      have h2 := hre j k a
      rw [Complex.mul_re, h1, mul_zero, zero_sub, neg_eq_zero] at h2
      exact Complex.ext h1 ((mul_eq_zero.1 h2).resolve_left ha)
    · push_neg at hreal
      have hσ : (starRingEnd ℂ).comp σ = σ := by
        ext a; simp [Complex.ext_iff, hreal a]
      have hPr : ∀ u : Fin N → ℂ, star (P.map σ *ᵥ u) = P.map σ *ᵥ star u := by
        intro u; funext i
        simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Matrix.map_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hs : star (σ (P i l)) = σ (P i l) := congr_fun (congr_arg DFunLike.coe hσ) (P i l)
        rw [hs]
      have hc2 : ∀ x, _root_.GlobalTheory.ChowHt.frameNorm (A σ) (star x) = _root_.GlobalTheory.ChowHt.frameNorm (A σ) x := by
        intro x
        have := h.conj σ x
        rw [hσ] at this
        exact this
      have hc1 : ∀ x, _root_.GlobalTheory.ChowHt.frameNorm (P.map σ * A' σ) (star x) =
          _root_.GlobalTheory.ChowHt.frameNorm (P.map σ * A' σ) x := by
        intro x
        have hx : P.map σ *ᵥ ((P.map σ)⁻¹ *ᵥ x) = x := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetPσ),
            Matrix.one_mulVec]
        have := h'.conj σ ((P.map σ)⁻¹ *ᵥ x)
        rw [hσ] at this
        conv_lhs => rw [← hx]
        conv_rhs => rw [← hx]
        rw [hPr, hB, hB]
        exact this
      have hcf : ∀ x y : Fin N → ℂ, star x = y →
          (star y ⬝ᵥ H *ᵥ y).re = (star x ⬝ᵥ H *ᵥ x).re := by
        intro x y hxy; rw [← hxy, hdiff, hdiff, hc1, hc2]
      have e2 : star (Pi.single j 1 + Complex.I • Pi.single k 1 : Fin N → ℂ) =
          Pi.single j 1 + (-Complex.I) • Pi.single k 1 := by
        funext i; simp [Pi.single_apply]; split_ifs <;> simp
      have e1 := hcf _ _ e2
      rw [hpair, hpair] at e1
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.normSq_neg] at e1
      exact Complex.ext h1 (by simp only [Matrix.zero_apply, Complex.zero_im]; linarith)
  have hsq' : _root_.GlobalTheory.ChowHt.frameNorm (P.map σ * A' σ) z ^ 2 = _root_.GlobalTheory.ChowHt.frameNorm (A σ) z ^ 2 := by
    have := hdiff z
    rw [hHz, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re] at this
    linarith
  have n1 : 0 ≤ _root_.GlobalTheory.ChowHt.frameNorm (P.map σ * A' σ) z := by unfold _root_.GlobalTheory.ChowHt.frameNorm; positivity
  have n2 : 0 ≤ _root_.GlobalTheory.ChowHt.frameNorm (A σ) z := by unfold _root_.GlobalTheory.ChowHt.frameNorm; positivity
  exact (sq_eq_sq₀ n1 n2).1 hsq'
end GlobalTheory.ImageHeightUnique
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField Module GlobalTheory.ChowHt GlobalTheory.CompHt
open GlobalTheory GlobalTheory.ImageHeightUnique
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] {N : ℕ}
set_option autoImplicit false
open MvPolynomial NumberField Module
open scoped Matrix
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] {N : ℕ}
namespace GlobalTheory.ImageHeightUnique
namespace _root_.GlobalTheory.ImageHeightUnique
theorem _root_.solution {Nm : (K →+* ℂ) → V → ℝ} {L : Submodule (𝓞 K) V} {n n' B : ℕ} {b b' : Basis (Fin N) K V}
    {w : Matrix (Fin N) (Fin n) K} {w' : Matrix (Fin N) (Fin n') K} {A A' : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (h : _root_.GlobalTheory.CompHt.IsFrame Nm L b w A) (h' : _root_.GlobalTheory.CompHt.IsFrame Nm L b' w' A') (δ : ℕ) (f : MvPolynomial (Fin B × Fin N) K) :
    _root_.GlobalTheory.ChowHt.formHeight δ w' A' (_root_.GlobalTheory.ChowHt.linSubst (b.toMatrix b') f) = _root_.GlobalTheory.ChowHt.formHeight δ w A f := by
  obtain ⟨U, hU⟩ := exists_integral_matrix_toMatrix_mul_eq_of_isFrame h h'
  obtain ⟨U', hU'⟩ := exists_integral_matrix_toMatrix_mul_eq_of_isFrame h' h
  set P := b.toMatrix b' with hP
  have hflip : P * b'.toMatrix b = 1 := Basis.toMatrix_mul_toMatrix_flip b b'
  have hw : P * w' * U'.map ((↑) : 𝓞 K → K) = w := by
    rw [Matrix.mul_assoc, ← hU', ← Matrix.mul_assoc, hflip, Matrix.one_mul]
  have hdetP : P.det ≠ 0 := by
    intro h0
    have h1 := congr_arg Matrix.det hflip
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hfin : ∀ v : FinitePlace K, _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (_root_.GlobalTheory.ChowHt.linSubst w' (_root_.GlobalTheory.ChowHt.linSubst P f)) =
      _root_.ReciprocityTheory.MultiplicativeHeights.gaussAbs v (_root_.GlobalTheory.ChowHt.linSubst w f) := by
    intro v
    have e1 : _root_.GlobalTheory.ChowHt.linSubst w' (_root_.GlobalTheory.ChowHt.linSubst P f) =
        _root_.GlobalTheory.ChowHt.linSubst (U.map ((↑) : 𝓞 K → K)) (_root_.GlobalTheory.ChowHt.linSubst w f) := by
      rw [_root_.GlobalTheory.HeightUnique.linSubst_linSubst, _root_.GlobalTheory.HeightUnique.linSubst_linSubst, hU]
    have e2 : _root_.GlobalTheory.ChowHt.linSubst w f = _root_.GlobalTheory.ChowHt.linSubst (U'.map ((↑) : 𝓞 K → K))
        (_root_.GlobalTheory.ChowHt.linSubst w' (_root_.GlobalTheory.ChowHt.linSubst P f)) := by
      rw [_root_.GlobalTheory.HeightUnique.linSubst_linSubst, _root_.GlobalTheory.HeightUnique.linSubst_linSubst, ← Matrix.mul_assoc, hw]
    refine le_antisymm ?_ ?_
    · rw [e1]; exact gaussAbs_linSubst_integral_matrix_le v U _
    · rw [e2]; exact gaussAbs_linSubst_integral_matrix_le v U' _
  have harch : ∀ σ : K →+* ℂ, _root_.ReciprocityTheory.MultiplicativeHeights.blockSphereMean B N (_root_.GlobalTheory.ChowHt.linSubst (A' σ)
      (MvPolynomial.map σ (_root_.GlobalTheory.ChowHt.linSubst P f))) =
      _root_.ReciprocityTheory.MultiplicativeHeights.blockSphereMean B N (_root_.GlobalTheory.ChowHt.linSubst (A σ) (MvPolynomial.map σ f)) := by
    intro σ
    rw [_root_.GlobalTheory.ImageHeightUnique.map_linSubst, _root_.GlobalTheory.HeightUnique.linSubst_linSubst]
    refine _root_.GlobalTheory.SphereMeanFrame.blockSphereMean_eq_of_frameNorm_eq B N _ _ ?_
      (h.herm σ) (frameNorm_toMatrix_map_mul_eq_of_isFrame h h' σ) _
    rw [Matrix.det_mul, show ((b.toMatrix b').map σ).det = σ (b.toMatrix b').det from
      (RingHom.map_det σ _).symm]
    exact mul_ne_zero ((map_ne_zero σ).2 hdetP) (h'.herm σ)
  unfold _root_.GlobalTheory.ChowHt.formHeight
  simp only [hfin, harch]
end _root_.GlobalTheory.ImageHeightUnique
end GlobalTheory.ImageHeightUnique
