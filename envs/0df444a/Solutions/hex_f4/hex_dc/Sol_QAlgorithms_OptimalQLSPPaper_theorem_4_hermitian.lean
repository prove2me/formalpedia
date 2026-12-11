-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.theorem_4_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T22:22:22.676815+00:00
-- url     : https://prove2.me/submissions/ad3e880a-fae0-4290-a2ad-07b30c214580

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces
import Theorems.hex_f3.hex_07.Thm_QAlgorithms_OptimalQLSPPaper_theorem_5
import Theorems.hex_35.hex_f7.Thm_QAlgorithms_OptimalQLSPPaper_theorem_6

set_option autoImplicit false

noncomputable section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder MatrixOrder

namespace Theorem4HermitianProof

open QAlgorithms QAlgorithms.OptimalQLSPPaper
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Matrix, Unitary, `specNorm`, and Trace-Norm Helpers -/

private lemma unitary_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma unitary_conjTranspose_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact unitary_conjTranspose_mul hU

private lemma submatrix_mem_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {M : Matrix κ κ ℂ}
    (hM : M ∈ Matrix.unitaryGroup κ ℂ) :
    M.submatrix e e ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [Matrix.star_eq_conjTranspose, show (M.submatrix e e)ᴴ = Mᴴ.submatrix e e from rfl,
    Matrix.submatrix_mul_equiv M Mᴴ e e e, ← Matrix.star_eq_conjTranspose, hM,
    Matrix.submatrix_one_equiv]

private lemma controlled_mem_unitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) :
    controlled U ∈ Matrix.unitaryGroup (Bool × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rcases p with ⟨a, x⟩
  rcases q with ⟨b, y⟩
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · cases a
      · simp [controlled, Matrix.star_apply, Matrix.one_apply]
      · have hU' : (U * star U) x y = (1 : Matrix κ κ ℂ) x y := by rw [hU]
        simpa [controlled, Matrix.star_apply, Matrix.mul_apply, Matrix.one_apply] using hU'
    · intro c _ hca
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [controlled, Matrix.star_apply, hca.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ _))
  · simp only [Prod.mk.injEq, hab, false_and, if_false]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hca : a = c
    · subst hca
      simp [controlled, Matrix.star_apply, Ne.symm hab]
    · simp [controlled, hca]

private lemma kronecker_mem_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    Matrix.kronecker U V ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU hV ⊢
  have hstar : star (Matrix.kronecker U V) = Matrix.kronecker (star U) (star V) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Matrix.star_apply]
  have hmul : Matrix.kronecker U V * Matrix.kronecker (star U) (star V) =
      Matrix.kronecker (U * star U) (V * star V) :=
    (Matrix.mul_kronecker_mul U (star U) V (star V)).symm
  rw [hstar, hmul, hU, hV]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [Matrix.one_apply, ha, hb]

private lemma kronecker_apply' {α β γ δ : Type*} (A : Matrix α β ℂ) (B : Matrix γ δ ℂ)
    (i : α × γ) (j : β × δ) :
    Matrix.kronecker A B i j = A i.1 j.1 * B i.2 j.2 :=
  Matrix.kroneckerMap_apply (· * ·) A B i j

private lemma kronecker_mul_one {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (X Y : Matrix α α ℂ) :
    Matrix.kronecker (X * Y) (1 : Matrix γ γ ℂ) =
      Matrix.kronecker X (1 : Matrix γ γ ℂ) * Matrix.kronecker Y (1 : Matrix γ γ ℂ) := by
  have h := (Matrix.mul_kronecker_mul X Y (1 : Matrix γ γ ℂ) (1 : Matrix γ γ ℂ)).symm
  rw [Matrix.one_mul] at h
  exact h.symm

private lemma controlled_mul_matrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X Y : Matrix κ κ ℂ) :
    controlled (X * Y) = controlled X * controlled Y := by
  ext ⟨a₁, p₁⟩ ⟨a₂, p₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases ha : a₁ = a₂
  · subst ha
    rw [Finset.sum_eq_single a₁]
    · cases a₁
      · simp [controlled, Matrix.mul_apply, Matrix.one_apply]
      · simp [controlled, Matrix.mul_apply]
    · intro b _ hba
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [controlled, hba.symm]
    · intro ha1; exact False.elim (ha1 (Finset.mem_univ _))
  · simp only [controlled, Matrix.of_apply, ha, if_false]
    symm
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hba : a₁ = b
    · subst hba; simp [ha]
    · simp [hba]

private lemma controlled_star {κ : Type*} [DecidableEq κ] (M : Matrix κ κ ℂ) :
    controlled (star M) = star (controlled M) := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  cases a₁ <;> cases a₂
  · by_cases hx : x₁ = x₂
    · simp [controlled, Matrix.star_apply, Matrix.one_apply, hx]
    · simp [controlled, Matrix.star_apply, Matrix.one_apply, hx, Ne.symm hx]
  · simp [controlled, Matrix.star_apply]
  · simp [controlled, Matrix.star_apply]
  · simp [controlled, Matrix.star_apply]

private lemma fromBlocks_mem_unitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {D : Matrix β β ℂ}
    (hA : A ∈ Matrix.unitaryGroup α ℂ) (hD : D ∈ Matrix.unitaryGroup β ℂ) :
    Matrix.fromBlocks A 0 0 D ∈ Matrix.unitaryGroup (α ⊕ β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hD ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← Matrix.star_eq_conjTranspose, hA, ← Matrix.star_eq_conjTranspose, hD]
  exact Matrix.fromBlocks_one

private def permMat {α : Type*} [DecidableEq α] (f : α → α) : Matrix α α ℂ :=
  Matrix.of fun y x => if y = f x then 1 else 0

private lemma permMat_mem_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) : permMat e ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y₁ y₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm y₁)]
  · by_cases h : y₁ = y₂
    · subst h; simp [permMat, Matrix.star_apply]
    · simp [permMat, Matrix.star_apply, h, Ne.symm h]
  · intro x _ hx
    have hne : y₁ ≠ e x := fun h => hx (by rw [h, e.symm_apply_apply])
    simp [permMat, hne]
  · intro hx
    exact False.elim (hx (Finset.mem_univ _))

private lemma specNorm_le_of_mulVec_bound {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℂ n,
      ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ m)‖ ≤ C * ‖x‖) :
    specNorm A ≤ C := by
  change ‖A‖ ≤ C
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

private lemma specNorm_submatrix_equiv_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix κ κ ℂ) :
    specNorm (M.submatrix e e) ≤ specNorm M := by
  refine specNorm_le_of_mulVec_bound _ (norm_nonneg M) fun x => ?_
  let x' : EuclideanSpace ℂ κ := WithLp.toLp 2 fun k => x (e.symm k)
  have hx_norm : ‖x'‖ = ‖x‖ := by
    have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv e.symm
        (fun k => ‖x' k‖ ^ 2) (fun i => ‖x i‖ ^ 2) fun k => by simp [x']
    nlinarith [norm_nonneg x', norm_nonneg x]
  have hmul : ∀ k : κ,
      (M *ᵥ WithLp.ofLp x') k = (M.submatrix e e *ᵥ WithLp.ofLp x) (e.symm k) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    exact (Fintype.sum_equiv e
      (fun i => M k (e i) * x i)
      (fun k' => M k k' * x' k')
      fun i => by simp [x']).symm
  have hy_norm :
      ‖(WithLp.toLp 2 (M.submatrix e e *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ ι)‖ =
      ‖(WithLp.toLp 2 (M *ᵥ WithLp.ofLp x') : EuclideanSpace ℂ κ)‖ := by
    have hsq :
        ‖(WithLp.toLp 2 (M.submatrix e e *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ ι)‖ ^ 2 =
        ‖(WithLp.toLp 2 (M *ᵥ WithLp.ofLp x') : EuclideanSpace ℂ κ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      symm
      exact Fintype.sum_equiv e.symm
        (fun k => ‖(M *ᵥ WithLp.ofLp x') k‖ ^ 2)
        (fun i => ‖(M.submatrix e e *ᵥ WithLp.ofLp x) i‖ ^ 2)
        fun k => by rw [hmul k]
    nlinarith [norm_nonneg (WithLp.toLp 2 (M.submatrix e e *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ ι),
      norm_nonneg (WithLp.toLp 2 (M *ᵥ WithLp.ofLp x') : EuclideanSpace ℂ κ)]
  rw [hy_norm]
  have hM := M.l2_opNorm_mulVec x'
  change ‖(WithLp.toLp 2 (M *ᵥ WithLp.ofLp x') : EuclideanSpace ℂ κ)‖ ≤ specNorm M * ‖x'‖ at hM
  rwa [hx_norm] at hM

private lemma specNorm_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix κ κ ℂ) :
    specNorm (M.submatrix e e) = specNorm M := by
  apply le_antisymm (specNorm_submatrix_equiv_le e M)
  have h := specNorm_submatrix_equiv_le e.symm (M.submatrix e e)
  have heq : (M.submatrix e e).submatrix e.symm e.symm = M := by
    ext i j; simp
  rwa [heq] at h

private lemma isUnit_and_inv_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {M : Matrix κ κ ℂ} (hM : IsUnit M) :
    IsUnit (M.submatrix e e) ∧ (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hR : M.submatrix e e * M⁻¹.submatrix e e = 1 := by
    rw [Matrix.submatrix_mul_equiv M M⁻¹ e e e, hMM, Matrix.submatrix_one_equiv]
  exact ⟨_root_.isUnit_iff_exists_inv.mpr ⟨M⁻¹.submatrix e e, hR⟩, Matrix.inv_eq_right_inv hR⟩

private lemma trace_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (D : Matrix ι ι ℂ) :
    (U * D * Uᴴ).trace = D.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul hU, one_mul]

private lemma hermitian_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) *
      (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  conv_lhs => rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

private lemma conj_diag_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (s : ι → ℂ)
    (hs : ∀ i, s i * star (s i) = 1) :
    U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  have hs_diag : Matrix.diagonal s * (Matrix.diagonal s)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact hs i
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U * Matrix.diagonal s * Uᴴ) * (U * ((Matrix.diagonal s)ᴴ * Uᴴ))
      = U * (Matrix.diagonal s * (Uᴴ * U) * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal s * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          rw [unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Uᴴ := by rw [hs_diag, Matrix.mul_one]
    _ = 1 := unitary_mul_conjTranspose hU

private lemma conj_diag_mul_conj_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d₁ d₂ : ι → ℂ) :
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
  calc (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
      = U * (Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
          rw [unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma cfc_sqrt_conjTranspose_mul_self_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    cfc Real.sqrt (Xᴴ * X) = CFC.abs X := by
  have h1 : Xᴴ * X = cfc (fun r : ℝ => r * r) X := by
    have hmul : X * X = cfc (fun r : ℝ => r * r) X := by
      have hid : cfc (fun r : ℝ => r) X = X := cfc_id ℝ X
      calc X * X = cfc (fun r : ℝ => r) X * cfc (fun r : ℝ => r) X := by rw [hid]
        _ = cfc (fun r : ℝ => r * r) X := (cfc_mul (fun r : ℝ => r) (fun r : ℝ => r) X).symm
    rw [hX.eq, hmul]
  have h2 : cfc Real.sqrt (cfc (fun r : ℝ => r * r) X) = cfc (fun r : ℝ => Real.sqrt (r * r)) X :=
    (cfc_comp Real.sqrt (fun r : ℝ => r * r) X).symm
  have h3 : cfc (fun r : ℝ => Real.sqrt (r * r)) X = cfc (fun r : ℝ => ‖r‖) X := by
    refine cfc_congr fun r _ => ?_
    rw [Real.sqrt_mul_self_eq_abs, Real.norm_eq_abs]
  rw [h1, h2, h3, ← CFC.abs_eq_cfc_norm X (Matrix.isHermitian_iff_isSelfAdjoint.mp hX)]

private lemma traceNorm_eq_sum_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    traceNorm X = ∑ i : ι, |hX.eigenvalues i| := by
  have h1 : cfc Real.sqrt (Xᴴ * X) = CFC.abs X :=
    cfc_sqrt_conjTranspose_mul_self_of_hermitian hX
  have h2 : CFC.abs X = cfc (fun r : ℝ => ‖r‖) X :=
    CFC.abs_eq_cfc_norm X (Matrix.isHermitian_iff_isSelfAdjoint.mp hX)
  have h3 : cfc (fun r : ℝ => ‖r‖) X = hX.cfc (fun r : ℝ => ‖r‖) :=
    Matrix.IsHermitian.cfc_eq hX _
  have h4 : (hX.cfc (fun r : ℝ => ‖r‖)).trace = ∑ i : ι, ((|hX.eigenvalues i| : ℝ) : ℂ) := by
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      trace_conj_unitary hX.eigenvectorUnitary.prop, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rfl
  unfold traceNorm
  rw [h1, h2, h3, h4, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma unitary_entry_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i j : ι) :
    ‖W i j‖ ≤ 1 := by
  have h1 : (Wᴴ * W) j j = 1 := by rw [unitary_conjTranspose_mul hW, Matrix.one_apply_eq]
  have h2 : ∑ k : ι, ‖W k j‖ ^ 2 = 1 := by
    have h1' : (∑ k : ι, star (W k j) * W k j).re = (1 : ℂ).re := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrArg Complex.re h1
    simp only [Complex.one_re] at h1'
    rw [← h1', Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : star (W k j) * W k j = ((‖W k j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  have hsq : ‖W i j‖ ^ 2 ≤ 1 := by
    calc ‖W i j‖ ^ 2 ≤ ∑ k : ι, ‖W k j‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖W k j‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      _ = 1 := h2
  nlinarith [norm_nonneg (W i j)]

private lemma norm_trace_unitary_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    ‖Matrix.trace (W * X)‖ ≤ traceNorm X := by
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  let W' : Matrix ι ι ℂ := Uᴴ * W * U
  have hW' : W' ∈ Matrix.unitaryGroup ι ℂ :=
    mul_mem (mul_mem (unitary_conjTranspose_mem hU) hW) hU
  have htr : Matrix.trace (W * X) = ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
    calc Matrix.trace (W * X)
        = Matrix.trace (W * (U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ)) := by
            conv_lhs => rw [hermitian_spectral hX]
      _ = Matrix.trace ((W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace (W' * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            simp only [W', Matrix.mul_assoc]
      _ = ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
            simp [Matrix.trace, Matrix.mul_diagonal]
  rw [htr, traceNorm_eq_sum_abs_eigenvalues hX]
  calc ‖∑ i : ι, W' i i * (hX.eigenvalues i : ℂ)‖
      ≤ ∑ i : ι, ‖W' i i * (hX.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖W' i i‖ * |hX.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, 1 * |hX.eigenvalues i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (unitary_entry_norm_le_one hW' i i) (abs_nonneg _)
    _ = ∑ i : ι, |hX.eigenvalues i| := by simp

private lemma re_trace_unitary_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    (Matrix.trace (W * X)).re ≤ traceNorm X :=
  (Complex.re_le_norm _).trans (norm_trace_unitary_mul_le hX hW)

private lemma traceNorm_eq_trace_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ∃ S ∈ Matrix.unitaryGroup ι ℂ, traceNorm X = (Matrix.trace (S * X)).re := by
  let s : ι → ℂ := fun i => if 0 ≤ hX.eigenvalues i then 1 else -1
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  have hS : U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ :=
    conj_diag_unitary U hU s fun i => by dsimp [s]; split_ifs <;> simp
  refine ⟨U * Matrix.diagonal s * Uᴴ, hS, ?_⟩
  have hdiag : (fun i => s i * (hX.eigenvalues i : ℂ)) =
      (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) := by
    ext i
    dsimp [s]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; ring
  have hSX : (U * Matrix.diagonal s * Uᴴ) * X =
      U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rhs; rw [hermitian_spectral hX]
    rw [conj_diag_mul_conj_diag U hU s (fun i => (hX.eigenvalues i : ℂ)), hdiag]
  rw [hSX, trace_conj_unitary hU, Matrix.trace_diagonal,
    traceNorm_eq_sum_abs_eigenvalues hX, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma traceNorm_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    traceNorm (-A) = traceNorm A := by
  simp [traceNorm]

private lemma traceNorm_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    traceNorm A = A.trace.re := by
  have h1 : cfc Real.sqrt (Aᴴ * A) = CFC.abs A :=
    cfc_sqrt_conjTranspose_mul_self_of_hermitian hA.isHermitian
  unfold traceNorm
  rw [h1, CFC.abs_of_nonneg A hA.nonneg]

private lemma traceNorm_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨S, hS, hnorm⟩ := traceNorm_eq_trace_unitary (hX.add hY)
  rw [hnorm, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (re_trace_unitary_mul_le hX hS) (re_trace_unitary_mul_le hY hS)

private lemma traceNorm_smul_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    traceNorm ((c : ℂ) • X) = c * traceNorm X := by
  have hcX : ((c : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]
  apply le_antisymm
  · obtain ⟨S, hS, hnorm⟩ := traceNorm_eq_trace_unitary hcX
    rw [hnorm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (re_trace_unitary_mul_le hX hS) hc
  · obtain ⟨S, hS, hnorm⟩ := traceNorm_eq_trace_unitary hX
    rw [hnorm]
    calc c * (Matrix.trace (S * X)).re
        = (Matrix.trace (S * ((c : ℂ) • X))).re := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      _ ≤ traceNorm ((c : ℂ) • X) := re_trace_unitary_mul_le hcX hS

private lemma traceNorm_smul_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    traceNorm ((c : ℂ) • X) = |c| * traceNorm X := by
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc, traceNorm_smul_of_nonneg hc hX]
  · have hneg : 0 ≤ -c := by linarith
    have heq : (c : ℂ) • X = ((-c : ℝ) : ℂ) • (-X) := by
      rw [Complex.ofReal_neg, neg_smul, smul_neg, neg_neg]
    rw [heq, abs_of_neg (lt_of_not_ge hc), traceNorm_smul_of_nonneg hneg hX.neg, traceNorm_neg]

private def projInr {ι α β : Type*} (e : ι ≃ α ⊕ β) (X : Matrix ι ι ℂ) : Matrix β β ℂ :=
  Matrix.of fun i j => X (e.symm (Sum.inr i)) (e.symm (Sum.inr j))

private lemma projInr_posSemidef {ι α β : Type*} [Fintype ι] [Fintype β]
    (e : ι ≃ α ⊕ β) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (projInr e X).PosSemidef :=
  hX.submatrix (fun i => e.symm (Sum.inr i))

private lemma projInr_isHermitian {ι α β : Type*} (e : ι ≃ α ⊕ β) {X : Matrix ι ι ℂ}
    (hX : X.IsHermitian) : (projInr e X).IsHermitian := by
  ext i j
  simp only [projInr, Matrix.conjTranspose_apply, Matrix.of_apply]
  have h := congrFun (congrFun hX.eq (e.symm (Sum.inr i))) (e.symm (Sum.inr j))
  simpa [Matrix.conjTranspose_apply] using h

private lemma neg_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    -U ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  simpa [Matrix.star_eq_conjTranspose] using hU

private lemma projInr_sub {ι α β : Type*} (e : ι ≃ α ⊕ β) (X Y : Matrix ι ι ℂ) :
    projInr e (X - Y) = projInr e X - projInr e Y := by
  ext i j; simp [projInr]

private lemma projInr_traceNorm_le {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : ι ≃ α ⊕ β) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    traceNorm (projInr e X) ≤ traceNorm X := by
  obtain ⟨S, hS, hnorm⟩ := traceNorm_eq_trace_unitary (projInr_isHermitian e hX)
  let W₁ : Matrix ι ι ℂ := (Matrix.fromBlocks 1 0 0 S).submatrix e e
  let W₂ : Matrix ι ι ℂ := (Matrix.fromBlocks (-1) 0 0 S).submatrix e e
  have hW₁ : W₁ ∈ Matrix.unitaryGroup ι ℂ :=
    submatrix_mem_unitary e (fromBlocks_mem_unitary (one_mem _) hS)
  have hW₂ : W₂ ∈ Matrix.unitaryGroup ι ℂ :=
    submatrix_mem_unitary e (fromBlocks_mem_unitary (neg_mem_unitary (one_mem _)) hS)
  have hsum : Matrix.trace (W₁ * X) + Matrix.trace (W₂ * X) = 2 * Matrix.trace (S * projInr e X) := by
    have hW_sum : W₁ + W₂ = (Matrix.fromBlocks (0 : Matrix α α ℂ) 0 0 ((2 : ℂ) • S)).submatrix e e := by
      ext x y
      simp only [W₁, W₂, Matrix.add_apply, Matrix.submatrix_apply]
      cases e x <;> cases e y <;> simp [two_smul]
    rw [← Matrix.trace_add, ← Matrix.add_mul, hW_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_equiv e.symm
        (fun p : α ⊕ β => ∑ y : ι,
          Matrix.fromBlocks (0 : Matrix α α ℂ) 0 0 ((2 : ℂ) • S) (e (e.symm p)) (e y) * X y (e.symm p))
        (fun x : ι => ∑ y : ι,
          Matrix.fromBlocks (0 : Matrix α α ℂ) 0 0 ((2 : ℂ) • S) (e x) (e y) * X y x)
        (fun _ => rfl),
      Fintype.sum_sum_type]
    have hleft : (∑ a : α, ∑ y : ι,
        Matrix.fromBlocks (0 : Matrix α α ℂ) 0 0 ((2 : ℂ) • S) (e (e.symm (Sum.inl a))) (e y) *
          X y (e.symm (Sum.inl a))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun y _ => ?_
      simp only [Equiv.apply_symm_apply]
      cases e y <;> simp
    rw [hleft, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Fintype.sum_equiv e.symm
        (fun q : α ⊕ β =>
          Matrix.fromBlocks (0 : Matrix α α ℂ) 0 0 ((2 : ℂ) • S) (e (e.symm (Sum.inr b))) (e (e.symm q)) *
            X (e.symm q) (e.symm (Sum.inr b)))
        (fun y : ι =>
          Matrix.fromBlocks (0 : Matrix α α ℂ) 0 0 ((2 : ℂ) • S) (e (e.symm (Sum.inr b))) (e y) *
            X y (e.symm (Sum.inr b)))
        (fun _ => rfl),
      Fintype.sum_sum_type]
    have hzero : (∑ a : α,
        Matrix.fromBlocks (0 : Matrix α α ℂ) 0 0 ((2 : ℂ) • S) (e (e.symm (Sum.inr b)))
          (e (e.symm (Sum.inl a))) * X (e.symm (Sum.inl a)) (e.symm (Sum.inr b))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      simp
    rw [hzero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp [projInr, mul_assoc]
  have h1 : (Matrix.trace (W₁ * X)).re ≤ traceNorm X := re_trace_unitary_mul_le hX hW₁
  have h2 : (Matrix.trace (W₂ * X)).re ≤ traceNorm X := re_trace_unitary_mul_le hX hW₂
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, show ((2 : ℂ) * Matrix.trace (S * projInr e X)).re =
    2 * (Matrix.trace (S * projInr e X)).re from by simp] at hre
  linarith

private lemma abs_re_trace_projInr_sub_le {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : ι ≃ α ⊕ β) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (htr : X.trace = 0) :
    |(projInr e X).trace.re| ≤ (1 / 2 : ℝ) * traceNorm X := by
  let W : Matrix ι ι ℂ := (Matrix.fromBlocks (-1 : Matrix α α ℂ) 0 0 (1 : Matrix β β ℂ)).submatrix e e
  have hW : W ∈ Matrix.unitaryGroup ι ℂ :=
    submatrix_mem_unitary e (fromBlocks_mem_unitary (neg_mem_unitary (one_mem _)) (one_mem _))
  have hW_neg : -W ∈ Matrix.unitaryGroup ι ℂ := neg_mem_unitary hW
  have hX_split : ∑ a : α, X (e.symm (Sum.inl a)) (e.symm (Sum.inl a)) = -(projInr e X).trace := by
    have htr' : (∑ a : α, X (e.symm (Sum.inl a)) (e.symm (Sum.inl a))) + (projInr e X).trace = 0 := by
      have h0 : X.trace = (∑ a : α, X (e.symm (Sum.inl a)) (e.symm (Sum.inl a))) +
          (∑ b : β, X (e.symm (Sum.inr b)) (e.symm (Sum.inr b))) := by
        simp only [Matrix.trace, Matrix.diag]
        rw [← Fintype.sum_equiv e.symm (fun p => X (e.symm p) (e.symm p)) (fun x => X x x)
            (fun _ => rfl), Fintype.sum_sum_type]
      rw [← htr, h0]
      rfl
    exact eq_neg_of_add_eq_zero_left htr'
  have hWX : Matrix.trace (W * X) = 2 * (projInr e X).trace := by
    simp only [W, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_equiv e.symm
        (fun p : α ⊕ β => ∑ y : ι,
          Matrix.fromBlocks (-1 : Matrix α α ℂ) 0 0 (1 : Matrix β β ℂ) (e (e.symm p)) (e y) *
            X y (e.symm p))
        (fun x : ι => ∑ y : ι,
          Matrix.fromBlocks (-1 : Matrix α α ℂ) 0 0 (1 : Matrix β β ℂ) (e x) (e y) * X y x)
        (fun _ => rfl),
      Fintype.sum_sum_type]
    have hL : (∑ a : α, ∑ y : ι,
        Matrix.fromBlocks (-1 : Matrix α α ℂ) 0 0 (1 : Matrix β β ℂ) (e (e.symm (Sum.inl a))) (e y) *
          X y (e.symm (Sum.inl a))) =
        -(∑ a : α, X (e.symm (Sum.inl a)) (e.symm (Sum.inl a))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (e.symm (Sum.inl a))]
      · simp
      · intro y _ hy
        have hne : Sum.inl a ≠ e y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
        cases hy' : e y with
        | inl a' =>
            have ha' : a ≠ a' := fun h => hne (by rw [hy', h])
            simp [Equiv.apply_symm_apply, ha']
        | inr b' => simp [Equiv.apply_symm_apply]
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    have hR : (∑ b : β, ∑ y : ι,
        Matrix.fromBlocks (-1 : Matrix α α ℂ) 0 0 (1 : Matrix β β ℂ) (e (e.symm (Sum.inr b))) (e y) *
          X y (e.symm (Sum.inr b))) = (projInr e X).trace := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (e.symm (Sum.inr b))]
      · simp [projInr]
      · intro y _ hy
        have hne : Sum.inr b ≠ e y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
        cases hy' : e y with
        | inl a' => simp [Equiv.apply_symm_apply]
        | inr b' =>
            have hb' : b ≠ b' := fun h => hne (by rw [hy', h])
            simp [Equiv.apply_symm_apply, hb']
      · intro hb; exact False.elim (hb (Finset.mem_univ _))
    rw [hL, hR, hX_split]
    unfold Matrix.trace Matrix.diag
    ring
  have h1 : (Matrix.trace (W * X)).re ≤ traceNorm X := re_trace_unitary_mul_le hX hW
  have h2 : (Matrix.trace ((-W) * X)).re ≤ traceNorm X := re_trace_unitary_mul_le hX hW_neg
  have h1' : 2 * (projInr e X).trace.re ≤ traceNorm X := by
    have hr := congrArg Complex.re hWX
    simp only [show (2 * (projInr e X).trace).re = 2 * (projInr e X).trace.re from by simp] at hr
    linarith
  have h2' : -(2 * (projInr e X).trace.re) ≤ traceNorm X := by
    have hr : (Matrix.trace ((-W) * X)).re = -2 * (projInr e X).trace.re := by
      rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, hWX]
      simp
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma postselect_traceDistance_bound {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : ι ≃ α ⊕ β) {ρ τ : Matrix ι ι ℂ} {σ : Matrix β β ℂ} {q_ideal eps_M : ℝ}
    (hρ : ρ.PosSemidef) (hρ_tr : ρ.trace = 1)
    (hτ : τ.PosSemidef) (hτ_tr : τ.trace = 1)
    (hdist : traceDistance ρ τ ≤ eps_M)
    (hproj_τ : projInr e τ = (q_ideal : ℂ) • σ)
    (_hσ : σ.PosSemidef) (hσ_tr : σ.trace = 1)
    (hq_ideal : 1 / 3 ≤ q_ideal) (heps_pos : 0 < eps_M) (_heps_le : eps_M ≤ 1 / 12) :
    let q_inr := (projInr e ρ).trace.re
    1 / 4 ≤ q_inr ∧
      traceDistance ((q_inr : ℂ)⁻¹ • projInr e ρ) σ ≤ 6 * eps_M := by
  intro q_inr
  let A_mat := projInr e ρ
  let B_mat := projInr e τ
  have hB_tr : B_mat.trace.re = q_ideal := by
    dsimp [B_mat]
    rw [hproj_τ, Matrix.trace_smul, smul_eq_mul, hσ_tr, mul_one, Complex.ofReal_re]
  have htr0 : (ρ - τ).trace = 0 := by rw [Matrix.trace_sub, hρ_tr, hτ_tr, sub_self]
  have hnorm_diff : traceNorm (ρ - τ) ≤ 2 * eps_M := by
    unfold traceDistance at hdist
    linarith
  have hq_diff : |q_inr - q_ideal| ≤ eps_M := by
    have h1 := abs_re_trace_projInr_sub_le e (hρ.isHermitian.sub hτ.isHermitian) htr0
    rw [projInr_sub, Matrix.trace_sub, Complex.sub_re] at h1
    change |q_inr - B_mat.trace.re| ≤ (1 / 2 : ℝ) * traceNorm (ρ - τ) at h1
    rw [hB_tr] at h1
    linarith
  have hq_inr_ge : 1 / 4 ≤ q_inr := by
    have hle := (abs_le.mp hq_diff).1
    linarith
  have hq_inr_pos : 0 < q_inr := by linarith
  have hq_ideal_pos : 0 < q_ideal := by linarith
  refine ⟨hq_inr_ge, ?_⟩
  have hσ_eq : σ = (q_ideal : ℂ)⁻¹ • B_mat := by
    dsimp [B_mat]
    rw [hproj_τ, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hq_ideal_pos.ne', Complex.ofReal_one, one_smul]
  rw [hσ_eq]
  unfold traceDistance
  have hsplit : (q_inr : ℂ)⁻¹ • A_mat - (q_ideal : ℂ)⁻¹ • B_mat =
      ((q_inr⁻¹ : ℝ) : ℂ) • (A_mat - B_mat) + ((q_inr⁻¹ - q_ideal⁻¹ : ℝ) : ℂ) • B_mat := by
    push_cast
    rw [smul_sub, sub_smul]
    abel
  have hAB_herm : (A_mat - B_mat).IsHermitian :=
    (projInr_isHermitian e hρ.isHermitian).sub (projInr_isHermitian e hτ.isHermitian)
  have hB_psd : B_mat.PosSemidef := projInr_posSemidef e hτ
  have htri : traceNorm ((q_inr : ℂ)⁻¹ • A_mat - (q_ideal : ℂ)⁻¹ • B_mat) ≤
      q_inr⁻¹ * traceNorm (A_mat - B_mat) + |q_inr⁻¹ - q_ideal⁻¹| * B_mat.trace.re := by
    rw [hsplit]
    have h1_herm : (((q_inr⁻¹ : ℝ) : ℂ) • (A_mat - B_mat)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hAB_herm.eq]
      simp
    have h2_herm : (((q_inr⁻¹ - q_ideal⁻¹ : ℝ) : ℂ) • B_mat).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hB_psd.isHermitian.eq]
      simp
    have hle := traceNorm_add_le h1_herm h2_herm
    rw [traceNorm_smul_of_nonneg (inv_nonneg.mpr hq_inr_pos.le) hAB_herm,
      traceNorm_smul_real (q_inr⁻¹ - q_ideal⁻¹) hB_psd.isHermitian,
      traceNorm_of_posSemidef hB_psd] at hle
    exact hle
  have hAB_norm : traceNorm (A_mat - B_mat) ≤ 2 * eps_M := by
    calc traceNorm (A_mat - B_mat)
        = traceNorm (projInr e (ρ - τ)) := by rw [projInr_sub]
      _ ≤ traceNorm (ρ - τ) := projInr_traceNorm_le e (hρ.isHermitian.sub hτ.isHermitian)
      _ ≤ 2 * eps_M := hnorm_diff
  have hsec : |q_inr⁻¹ - q_ideal⁻¹| * B_mat.trace.re ≤ q_inr⁻¹ * eps_M := by
    rw [hB_tr]
    have heq : q_inr⁻¹ - q_ideal⁻¹ = (q_ideal - q_inr) / (q_inr * q_ideal) := by
      field_simp [hq_inr_pos.ne', hq_ideal_pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hq_inr_pos hq_ideal_pos), abs_sub_comm]
    calc |q_inr - q_ideal| / (q_inr * q_ideal) * q_ideal
        = |q_inr - q_ideal| / q_inr := by field_simp [hq_ideal_pos.ne']
      _ = q_inr⁻¹ * |q_inr - q_ideal| := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ q_inr⁻¹ * eps_M := mul_le_mul_of_nonneg_left hq_diff (inv_nonneg.mpr hq_inr_pos.le)
  have h1 : q_inr⁻¹ * traceNorm (A_mat - B_mat) ≤ q_inr⁻¹ * (2 * eps_M) :=
    mul_le_mul_of_nonneg_left hAB_norm (inv_nonneg.mpr hq_inr_pos.le)
  have hinv_le : q_inr⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ hq_inr_pos (by norm_num)]
    linarith
  have htot : traceNorm ((q_inr : ℂ)⁻¹ • A_mat - (q_ideal : ℂ)⁻¹ • B_mat) ≤ q_inr⁻¹ * (3 * eps_M) := by
    linarith
  have htot2 : q_inr⁻¹ * (3 * eps_M) ≤ 4 * (3 * eps_M) :=
    mul_le_mul_of_nonneg_right hinv_le (by positivity)
  linarith

/-! ## Section 2: Enlarged System, State-Prep Oracle, and Block-Encoding -/

private def e_sys (N : ℕ) : Fin (N * N + N) ≃ Fin N × Fin N ⊕ Fin N :=
  (finSumFinEquiv.symm : Fin (N * N + N) ≃ Fin (N * N) ⊕ Fin N).trans
    (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl (Fin N)))

private def e_prod (N : ℕ) : Fin (N + 1) × Fin N ≃ Fin N × Fin N ⊕ Fin N where
  toFun p := if h : p.1.val < N then Sum.inl (⟨p.1.val, h⟩, p.2) else Sum.inr p.2
  invFun s := match s with
    | Sum.inl (j, i) => (⟨j.val, by omega⟩, i)
    | Sum.inr i => (⟨N, by omega⟩, i)
  left_inv p := by
    rcases p with ⟨t, i⟩
    dsimp
    by_cases h : t.val < N
    · rw [dif_pos h]
    · rw [dif_neg h]; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  right_inv s := by
    cases s with
    | inl p => rcases p with ⟨j, i⟩; dsimp; rw [if_pos j.isLt]
    | inr i => dsimp; simp

private def e_N1N (N : ℕ) : Fin (N * N + N) ≃ Fin (N + 1) × Fin N :=
  (e_sys N).trans (e_prod N).symm

private def b_M {N : ℕ} (bvec : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin (N * N + N)) :=
  WithLp.toLp 2 fun x => match e_sys N x with
    | Sum.inl _ => 0
    | Sum.inr i => bvec i

private lemma b_M_apply_symm {N : ℕ} (bvec : EuclideanSpace ℂ (Fin N)) (p : Fin N × Fin N ⊕ Fin N) :
    b_M bvec ((e_sys N).symm p) = Sum.elim (0 : Fin N × Fin N → ℂ) (WithLp.ofLp bvec) p := by
  cases p <;> simp [b_M]

private lemma b_M_norm {N : ℕ} (bvec : EuclideanSpace ℂ (Fin N)) :
    ‖b_M bvec‖ = ‖bvec‖ := by
  have hsq : ‖b_M bvec‖ ^ 2 = ‖bvec‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv (e_sys N).symm
        (fun p => ‖b_M bvec ((e_sys N).symm p)‖ ^ 2)
        (fun x => ‖b_M bvec x‖ ^ 2) (fun _ => rfl),
      Fintype.sum_sum_type]
    have h0 : ∑ p : Fin N × Fin N, ‖b_M bvec ((e_sys N).symm (Sum.inl p))‖ ^ 2 = 0 := by
      simp [b_M]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b_M]
  nlinarith [norm_nonneg (b_M bvec), norm_nonneg bvec]

private lemma b_M_ne_zero {N : ℕ} {bvec : EuclideanSpace ℂ (Fin N)} (hb : bvec ≠ 0) :
    b_M bvec ≠ 0 := by
  intro h
  apply hb
  rw [← norm_eq_zero, ← b_M_norm, h, norm_zero]

private def qCast {a b : ℕ} (h : a = b) : Qubits a ≃ Qubits b :=
  Equiv.piCongrLeft' (fun _ => Bool) (finCongr h)

private lemma bitsToNat_qCast {a b : ℕ} (h : a = b) (z : Qubits a) :
    bitsToNat (qCast h z) = bitsToNat z := by
  subst h; rfl

private lemma bitsToNat_append {p q : ℕ} (u : Qubits p) (v : Qubits q) :
    bitsToNat (Fin.append u v) = bitsToNat u * 2 ^ q + bitsToNat v := by
  unfold bitsToNat
  rw [Fin.sum_univ_add, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.append_left]
    cases u i
    · simp
    · have hexp : p + q - 1 - (Fin.castAdd q i : ℕ) = (p - 1 - i.val) + q := by
        simp only [Fin.val_castAdd]
        omega
      rw [if_pos rfl, if_pos rfl, hexp, pow_add]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.append_right]
    cases v j
    · simp
    · have hexp : p + q - 1 - (Fin.natAdd p j : ℕ) = q - 1 - j.val := by
        simp only [Fin.val_natAdd]
        omega
      rw [if_pos rfl, if_pos rfl, hexp]

private lemma bitsToNat_lt_two_pow {m : ℕ} (z : Qubits m) : bitsToNat z < 2 ^ m := by
  rw [← bitsEquivFin_apply]
  exact (bitsEquivFin m z).isLt

private def sigmaM (N : ℕ) (_hN : 0 < N) :
    Equiv.Perm (Fin (2 ^ Nat.clog 2 (N * N + N))) :=
  let M_pow := 2 ^ Nat.clog 2 (N * N + N)
  have hN_sq : N ≤ N * N := Nat.le_mul_self N
  have hle : N * N + N ≤ M_pow := Nat.le_pow_clog (by norm_num) (N * N + N)
  let f : Fin M_pow → Fin M_pow := fun k =>
    if hk1 : k.val < N then ⟨N * N + k.val, by omega⟩
    else if hk2 : N * N ≤ k.val ∧ k.val < N * N + N then ⟨k.val - N * N, by omega⟩
    else k
  have hinv : Function.LeftInverse f f := by
    intro k
    dsimp [f]
    by_cases hk1 : k.val < N
    · rw [dif_pos hk1, dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
      exact Fin.ext (by dsimp; omega)
    · rw [dif_neg hk1]
      by_cases hk2 : N * N ≤ k.val ∧ k.val < N * N + N
      · rw [dif_pos hk2, dif_pos (by dsimp; omega)]
        exact Fin.ext (by dsimp; omega)
      · rw [dif_neg hk2, dif_neg hk1, dif_neg hk2]
  ⟨f, f, hinv, hinv⟩

private def piAddr (N : ℕ) (hN : 0 < N) :
    Equiv.Perm (Qubits (Nat.clog 2 (N * N + N))) :=
  (bitsEquivFin _).trans ((sigmaM N hN).trans (bitsEquivFin _).symm)

private lemma piAddr_involutive (N : ℕ) (hN : 0 < N)
    (z : Qubits (Nat.clog 2 (N * N + N))) :
    piAddr N hN (piAddr N hN z) = z := by
  dsimp [piAddr]
  rw [Equiv.apply_symm_apply]
  have hinv : ∀ k, (sigmaM N hN) ((sigmaM N hN) k) = k := (sigmaM N hN).left_inv
  rw [hinv, Equiv.symm_apply_apply]

private lemma clog_le_enlarged (N : ℕ) (_hN : 0 < N) :
    Nat.clog 2 N ≤ Nat.clog 2 (N * N + N) := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  have h1 : N ≤ N * N + N := by
    have := Nat.le_mul_self N
    omega
  exact le_trans h1 (Nat.le_pow_clog (by norm_num) _)

private def ePrepEquiv (N w : ℕ) (hN : 0 < N) :
    Qubits (Nat.clog 2 (N * N + N) + w) ≃
      Qubits (Nat.clog 2 (N * N + N) - Nat.clog 2 N) × Qubits (Nat.clog 2 N + w) :=
  let hle := clog_le_enlarged N hN
  (qCast (by omega :
      Nat.clog 2 (N * N + N) + w = (Nat.clog 2 (N * N + N) - Nat.clog 2 N) + (Nat.clog 2 N + w))).trans
    (qubitsAppendEquiv _ _)

private lemma ePrepEquiv_zero (N w : ℕ) (hN : 0 < N) :
    ePrepEquiv N w hN (fun _ => false) = (fun _ => false, fun _ => false) := by
  ext <;> rfl

private lemma ePrepEquiv_fst_append (N w : ℕ) (hN : 0 < N)
    (z : Qubits (Nat.clog 2 (N * N + N) + w)) :
    let m_N := Nat.clog 2 N
    let m_M := Nat.clog 2 (N * N + N)
    let pad := m_M - m_N
    let addr := (qubitsAppendEquiv m_M w z).1
    let wrk := (qubitsAppendEquiv m_M w z).2
    let p := ePrepEquiv N w hN z
    let addr_pair := qubitsAppendEquiv pad m_N (qCast (by have := clog_le_enlarged N hN; omega) addr)
    p.1 = addr_pair.1 ∧
      (qubitsAppendEquiv m_N w p.2).1 = addr_pair.2 ∧
      (qubitsAppendEquiv m_N w p.2).2 = wrk := by
  have hle := clog_le_enlarged N hN
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext i
    simp [ePrepEquiv, qubitsAppendEquiv, qCast, finCongr]
    try exact congrArg z (Fin.ext (by simp; try omega))

private def simBM_step2 (N : ℕ) (hN : 0 < N) (w : ℕ) :
    Matrix (Qubits (Nat.clog 2 (N * N + N) + w)) (Qubits (Nat.clog 2 (N * N + N) + w)) ℂ :=
  (Matrix.kronecker (permMat (piAddr N hN)) (1 : Matrix (Qubits w) (Qubits w) ℂ)).submatrix
    (qubitsAppendEquiv (Nat.clog 2 (N * N + N)) w)
    (qubitsAppendEquiv (Nat.clog 2 (N * N + N)) w)

private lemma simBM_step2_mem_unitary (N : ℕ) (hN : 0 < N) (w : ℕ) :
    simBM_step2 N hN w ∈ Matrix.unitaryGroup (Qubits (Nat.clog 2 (N * N + N) + w)) ℂ :=
  submatrix_mem_unitary _ (kronecker_mem_unitary (permMat_mem_unitary (piAddr N hN)) (one_mem _))

private def simBM_step1 (N : ℕ) (hN : 0 < N) (w : ℕ)
    (O4 : Matrix (Qubits (Nat.clog 2 N + w)) (Qubits (Nat.clog 2 N + w)) ℂ) :
    Matrix (Qubits (Nat.clog 2 (N * N + N) + w)) (Qubits (Nat.clog 2 (N * N + N) + w)) ℂ :=
  (Matrix.kronecker (1 : Matrix (Qubits (Nat.clog 2 (N * N + N) - Nat.clog 2 N))
    (Qubits (Nat.clog 2 (N * N + N) - Nat.clog 2 N)) ℂ) O4).submatrix
      (ePrepEquiv N w hN) (ePrepEquiv N w hN)

private lemma simBM_step1_mem_unitary (N : ℕ) (hN : 0 < N) (w : ℕ)
    {O4 : Matrix (Qubits (Nat.clog 2 N + w)) (Qubits (Nat.clog 2 N + w)) ℂ}
    (hO4 : O4 ∈ Matrix.unitaryGroup (Qubits (Nat.clog 2 N + w)) ℂ) :
    simBM_step1 N hN w O4 ∈ Matrix.unitaryGroup (Qubits (Nat.clog 2 (N * N + N) + w)) ℂ :=
  submatrix_mem_unitary _ (kronecker_mem_unitary (one_mem _) hO4)

private lemma act_submatrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (M : Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    act (M.submatrix e e) ψ y =
      act M (WithLp.toLp 2 fun k => ψ (e.symm k)) (e y) := by
  simp only [act, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

private lemma simBM_isWorkspaceStatePrep {N w : ℕ} (hN : 0 < N)
    {bvec : EuclideanSpace ℂ (Fin N)}
    {O4 : Matrix (Qubits (Nat.clog 2 N + w)) (Qubits (Nat.clog 2 N + w)) ℂ}
    (hO4 : LinearSystemAccess.IsWorkspaceStatePrep bvec O4) :
    LinearSystemAccess.IsWorkspaceStatePrep (b_M bvec)
      (simBM_step2 N hN w * simBM_step1 N hN w O4) := by
  rcases hO4 with ⟨_, hb, hU4, garbage, hgarb, hact4⟩
  let m_N := Nat.clog 2 N
  let m_M := Nat.clog 2 (N * N + N)
  let pad := m_M - m_N
  have hn_M : 0 < N * N + N := by omega
  have hle : m_N ≤ m_M := clog_le_enlarged N hN
  refine ⟨hn_M, b_M_ne_zero hb,
    mul_mem (simBM_step2_mem_unitary N hN w) (simBM_step1_mem_unitary N hN w hU4),
    garbage, hgarb, ?_⟩
  intro z
  change act (simBM_step2 N hN w * simBM_step1 N hN w O4) (zeroKet (m_M + w)) z = _
  have hact_mul : act (simBM_step2 N hN w * simBM_step1 N hN w O4) (zeroKet (m_M + w)) z =
      act (simBM_step2 N hN w) (act (simBM_step1 N hN w O4) (zeroKet (m_M + w))) z := by
    simp [act, Matrix.mulVec_mulVec]
  rw [hact_mul]
  have hstep1 : ∀ y : Qubits (m_M + w),
      act (simBM_step1 N hN w O4) (zeroKet (m_M + w)) y =
        (if (ePrepEquiv N w hN y).1 = (fun _ => false)
         then padState m_N (normalizedVec bvec) (qubitsAppendEquiv m_N w (ePrepEquiv N w hN y).2).1 *
           garbage (qubitsAppendEquiv m_N w (ePrepEquiv N w hN y).2).2
         else 0) := by
    intro y
    rw [simBM_step1, act_submatrix_apply]
    have h0 : (WithLp.toLp 2 fun k : Qubits pad × Qubits (m_N + w) =>
        (zeroKet (m_M + w)) ((ePrepEquiv N w hN).symm k)) =
        WithLp.toLp 2 fun k => if k.1 = (fun _ => false) then (zeroKet (m_N + w)) k.2 else 0 := by
      ext ⟨a, x⟩
      simp only [zeroKet, ket, PiLp.single_apply]
      have hiff : (ePrepEquiv N w hN).symm (a, x) = (fun _ => false) ↔
          a = (fun _ => false) ∧ x = (fun _ => false) := by
        rw [Equiv.symm_apply_eq, ePrepEquiv_zero, Prod.ext_iff]
      rw [if_congr hiff rfl rfl]
      by_cases ha : a = (fun _ => false) <;> simp [ha]
    rw [h0]
    simp only [act, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    have hcollapse : ∀ a : Qubits pad,
        (∑ x : Qubits (m_N + w),
          Matrix.kronecker (1 : Matrix (Qubits pad) (Qubits pad) ℂ) O4
            (ePrepEquiv N w hN y) (a, x) *
            (if a = (fun _ => false) then (zeroKet (m_N + w)) x else 0)) =
        if a = (fun _ => false) ∧ (ePrepEquiv N w hN y).1 = (fun _ => false) then
          act O4 (zeroKet (m_N + w)) (ePrepEquiv N w hN y).2
        else 0 := by
      intro a
      by_cases ha : a = (fun _ => false)
      · subst ha
        by_cases hy1 : (ePrepEquiv N w hN y).1 = (fun _ => false)
        · rw [if_pos ⟨rfl, hy1⟩]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [kronecker_apply', hy1, Matrix.one_apply_eq, one_mul, if_pos rfl]
        · rw [if_neg (fun h => hy1 h.2)]
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [kronecker_apply', Matrix.one_apply_ne hy1, zero_mul, zero_mul]
      · simp only [ha, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    trans (∑ a : Qubits pad,
      if a = (fun _ => false) ∧ (ePrepEquiv N w hN y).1 = (fun _ => false) then
        act O4 (zeroKet (m_N + w)) (ePrepEquiv N w hN y).2
      else 0)
    · exact Finset.sum_congr rfl fun a _ => hcollapse a
    rw [Finset.sum_eq_single (fun _ => false)]
    · by_cases hy1 : (ePrepEquiv N w hN y).1 = (fun _ => false)
      · simp only [hy1, and_self, ↓reduceIte]; exact hact4 _
      · simp [hy1]
    · intro a _ ha
      simp [ha]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hstep1_clean : ∀ y : Qubits (m_M + w),
      act (simBM_step1 N hN w O4) (zeroKet (m_M + w)) y =
        (if hlt : bitsToNat (qubitsAppendEquiv m_M w y).1 < N then
          normalizedVec bvec ⟨bitsToNat (qubitsAppendEquiv m_M w y).1, hlt⟩ else 0) *
          garbage (qubitsAppendEquiv m_M w y).2 := by
    intro y
    rw [hstep1 y]
    rcases ePrepEquiv_fst_append N w hN y with ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    dsimp only [m_N, m_M, pad]
    set addr := (qubitsAppendEquiv (Nat.clog 2 (N * N + N)) w y).1
    set addr_pair := qubitsAppendEquiv (Nat.clog 2 (N * N + N) - Nat.clog 2 N) (Nat.clog 2 N)
      (qCast (by have := clog_le_enlarged N hN; omega) addr)
    have haddr_bits : bitsToNat addr = bitsToNat addr_pair.1 * 2 ^ Nat.clog 2 N + bitsToNat addr_pair.2 := by
      have hq : qCast (by have := clog_le_enlarged N hN; omega :
            Nat.clog 2 (N * N + N) = (Nat.clog 2 (N * N + N) - Nat.clog 2 N) + Nat.clog 2 N) addr =
          Fin.append addr_pair.1 addr_pair.2 :=
        ((qubitsAppendEquiv (Nat.clog 2 (N * N + N) - Nat.clog 2 N) (Nat.clog 2 N)).symm_apply_apply _).symm
      rw [← bitsToNat_qCast (by have := clog_le_enlarged N hN; omega :
          Nat.clog 2 (N * N + N) = (Nat.clog 2 (N * N + N) - Nat.clog 2 N) + Nat.clog 2 N) addr,
        hq, bitsToNat_append]
    have hN_pow : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
    by_cases hp1 : addr_pair.1 = (fun _ => false)
    · have hp1_val : bitsToNat addr_pair.1 = 0 := by simp [bitsToNat, hp1]
      have hbits_eq : bitsToNat addr = bitsToNat addr_pair.2 := by
        rw [haddr_bits, hp1_val, zero_mul, zero_add]
      rw [if_pos hp1]
      simp only [padState, hbits_eq]
    · have hp1_pos : 0 < bitsToNat addr_pair.1 := by
        by_contra h0
        have h0' : bitsToNat addr_pair.1 = 0 := by omega
        apply hp1
        funext i
        by_contra hi
        have hti : addr_pair.1 i = true := by cases h : addr_pair.1 i <;> simp_all
        have hle1 : 2 ^ ((Nat.clog 2 (N * N + N) - Nat.clog 2 N) - 1 - i.val) ≤ bitsToNat addr_pair.1 := by
          unfold bitsToNat
          calc 2 ^ ((Nat.clog 2 (N * N + N) - Nat.clog 2 N) - 1 - i.val)
              = if addr_pair.1 i then 2 ^ ((Nat.clog 2 (N * N + N) - Nat.clog 2 N) - 1 - i.val) else 0 := by
                  simp [hti]
            _ ≤ ∑ j : Fin (Nat.clog 2 (N * N + N) - Nat.clog 2 N),
                  if addr_pair.1 j then 2 ^ ((Nat.clog 2 (N * N + N) - Nat.clog 2 N) - 1 - j.val) else 0 :=
                Finset.single_le_sum
                  (f := fun j => if addr_pair.1 j then
                    2 ^ ((Nat.clog 2 (N * N + N) - Nat.clog 2 N) - 1 - j.val) else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hpow_pos : 0 < 2 ^ ((Nat.clog 2 (N * N + N) - Nat.clog 2 N) - 1 - i.val) :=
          Nat.two_pow_pos _
        omega
      have hgeN : N ≤ bitsToNat addr := by
        rw [haddr_bits]
        have h1 : 2 ^ Nat.clog 2 N ≤ bitsToNat addr_pair.1 * 2 ^ Nat.clog 2 N :=
          Nat.le_mul_of_pos_left _ hp1_pos
        omega
      rw [if_neg hp1, dif_neg (by omega), zero_mul]
  rw [simBM_step2, act_submatrix_apply]
  simp only [act, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  let a0 := piAddr N hN (qubitsAppendEquiv m_M w z).1
  let w0 := (qubitsAppendEquiv m_M w z).2
  rw [Finset.sum_eq_single a0]
  · rw [Finset.sum_eq_single w0]
    · have hperm : permMat (piAddr N hN) (qubitsAppendEquiv m_M w z).1 a0 = 1 := by
        simp [permMat, a0, piAddr_involutive]
      have hid1 : (1 : Matrix (Qubits w) (Qubits w) ℂ) (qubitsAppendEquiv m_M w z).2 w0 = 1 := by
        simp [w0]
      rw [kronecker_apply', hperm, hid1, mul_one, one_mul]
      change act (simBM_step1 N hN w O4) (zeroKet (m_M + w)) ((qubitsAppendEquiv m_M w).symm (a0, w0)) = _
      rw [hstep1_clean ((qubitsAppendEquiv m_M w).symm (a0, w0))]
      simp only [Equiv.apply_symm_apply]
      congr 1
      have hbits_a0 : bitsToNat a0 = (sigmaM N hN (bitsEquivFin m_M (qubitsAppendEquiv m_M w z).1)).val := by
        dsimp [a0, piAddr]
        rw [← bitsEquivFin_apply, Equiv.apply_symm_apply]
      have hnorm_eq : ‖b_M bvec‖ = ‖bvec‖ := b_M_norm bvec
      have hN_sq : N ≤ N * N := Nat.le_mul_self N
      have hM_pow : N * N + N ≤ 2 ^ m_M := Nat.le_pow_clog (by norm_num) _
      set k := bitsToNat (qubitsAppendEquiv m_M w z).1
      have hk_lt : k < 2 ^ m_M := bitsToNat_lt_two_pow _
      have hk_eq : (bitsEquivFin m_M (qubitsAppendEquiv m_M w z).1).val = k := bitsEquivFin_apply _
      have ha0_val : bitsToNat a0 =
          if k < N then N * N + k
          else if N * N ≤ k ∧ k < N * N + N then k - N * N
          else k := by
        rw [hbits_a0]
        dsimp [sigmaM]
        have hx : (bitsEquivFin m_M (qubitsAppendEquiv m_M w z).1).val = k := hk_eq
        dsimp only [m_M] at hx ⊢
        by_cases h1 : k < N
        · rw [dif_pos (by rw [hx]; exact h1), if_pos h1]
          dsimp only; rw [hx]
        · rw [dif_neg (by rw [hx]; exact h1), if_neg h1]
          by_cases h2 : N * N ≤ k ∧ k < N * N + N
          · rw [dif_pos (by rw [hx]; exact h2), if_pos h2]
            dsimp only; rw [hx]
          · rw [dif_neg (by rw [hx]; exact h2), if_neg h2]
            exact hx
      simp only [padState]
      by_cases hk1 : k < N
      · rw [dif_neg (by rw [ha0_val, if_pos hk1]; omega),
          dif_pos (by change k < N * N + N; omega)]
        have heinl : (e_sys N ⟨k, by omega⟩) = Sum.inl (finProdFinEquiv.symm ⟨k, by omega⟩) := by
          simp only [e_sys, Equiv.trans_apply, Equiv.sumCongr_apply]
          have hsum : finSumFinEquiv.symm (⟨k, by omega⟩ : Fin (N * N + N)) =
              Sum.inl ⟨k, by omega⟩ := by
            rw [Equiv.symm_apply_eq]
            apply Fin.ext
            simp [finSumFinEquiv]
          rw [hsum]
          rfl
        dsimp only [k, m_M] at heinl
        simp [normalizedVec, b_M, heinl]
      · by_cases hk2 : N * N ≤ k ∧ k < N * N + N
        · rw [dif_pos (by rw [ha0_val, if_neg hk1, if_pos hk2]; omega),
            dif_pos (by change k < N * N + N; exact hk2.2)]
          have ha0_sub : bitsToNat a0 = k - N * N := by rw [ha0_val, if_neg hk1, if_pos hk2]
          have heinr : (e_sys N ⟨k, hk2.2⟩) = Sum.inr ⟨k - N * N, by omega⟩ := by
            simp only [e_sys, Equiv.trans_apply, Equiv.sumCongr_apply]
            have hsum : finSumFinEquiv.symm (⟨k, hk2.2⟩ : Fin (N * N + N)) =
                Sum.inr ⟨k - N * N, by omega⟩ := by
              rw [Equiv.symm_apply_eq]
              apply Fin.ext
              simp [finSumFinEquiv]
              omega
            rw [hsum]
            rfl
          dsimp only [k, m_M] at heinr ha0_sub
          rw [normalizedVec, normalizedVec, hnorm_eq]
          simp only [PiLp.smul_apply, b_M, heinr]
          exact congrArg (fun idx : Fin N => (‖bvec‖⁻¹ : ℝ) • bvec idx)
            (Fin.ext (by dsimp only [a0, k, m_M] at ha0_sub ⊢; exact ha0_sub))
        · rw [dif_neg (by rw [ha0_val, if_neg hk1, if_neg hk2]; exact hk1)]
          by_cases hk_nM : k < N * N + N
          · rw [dif_pos hk_nM]
            have heinl : (e_sys N ⟨k, hk_nM⟩) = Sum.inl (finProdFinEquiv.symm ⟨k, by omega⟩) := by
              simp only [e_sys, Equiv.trans_apply, Equiv.sumCongr_apply]
              have hsum : finSumFinEquiv.symm (⟨k, hk_nM⟩ : Fin (N * N + N)) =
                  Sum.inl ⟨k, by omega⟩ := by
                rw [Equiv.symm_apply_eq]
                apply Fin.ext
                simp [finSumFinEquiv]
              rw [hsum]
              rfl
            dsimp only [k, m_M] at heinl
            simp [normalizedVec, b_M, heinl]
          · rw [dif_neg hk_nM]
    · intro w' _ hw'
      have h0 : (1 : Matrix (Qubits w) (Qubits w) ℂ) (qubitsAppendEquiv m_M w z).2 w' = 0 :=
        Matrix.one_apply_ne (Ne.symm hw')
      rw [kronecker_apply']
      change _ * (1 : Matrix (Qubits w) (Qubits w) ℂ) (qubitsAppendEquiv m_M w z).2 w' * _ = 0
      rw [h0, mul_zero, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro a _ ha
    refine Finset.sum_eq_zero fun w' _ => ?_
    have hne : (qubitsAppendEquiv m_M w z).1 ≠ piAddr N hN a := by
      intro heq
      apply ha
      have h1 := congrArg (piAddr N hN) heq
      rw [piAddr_involutive] at h1
      exact h1.symm
    rw [kronecker_apply']
    change permMat (piAddr N hN) (qubitsAppendEquiv m_M w z).1 a * _ * _ = 0
    rw [show permMat (piAddr N hN) (qubitsAppendEquiv m_M w z).1 a = 0 from if_neg hne,
      zero_mul, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private def simO {N a_5 w : ℕ} (hN : 0 < N)
    (c5_U : Matrix (Qubits a_5 × (Fin N × Fin N ⊕ Fin N))
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)) ℂ)
    (O4 : Matrix (Qubits (Nat.clog 2 N + w)) (Qubits (Nat.clog 2 N + w)) ℂ) :
    (k : Fin 2) → Matrix (BlockQLSPRegs a_5 (N * N + N) w k)
      (BlockQLSPRegs a_5 (N * N + N) w k) ℂ
  | ⟨0, _⟩ =>
      let e_blk := Equiv.prodCongr (Equiv.refl (Qubits a_5)) (e_sys N)
      c5_U.submatrix e_blk e_blk
  | ⟨1, _⟩ => simBM_step2 N hN w * simBM_step1 N hN w O4
  | ⟨k + 2, hk⟩ => False.elim (by omega)

private lemma simO_isBlockEncoding {N a_5 : ℕ}
    {c5_U : Matrix (Qubits a_5 × (Fin N × Fin N ⊕ Fin N))
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)) ℂ}
    {M_blk : Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ}
    (hbe : IsBlockEncoding (zeroAnc a_5) c5_U 1 0 M_blk) :
    let e_blk := Equiv.prodCongr (Equiv.refl (Qubits a_5)) (e_sys N)
    IsBlockEncoding (zeroAnc a_5) (c5_U.submatrix e_blk e_blk) 1 0
      (M_blk.submatrix (e_sys N) (e_sys N)) := by
  intro e_blk
  refine ⟨submatrix_mem_unitary e_blk hbe.1, ?_⟩
  have hsub :
      ((1 : ℝ) : ℂ) • (Matrix.of fun i j : Fin (N * N + N) =>
        (c5_U.submatrix e_blk e_blk) (zeroAnc a_5, i) (zeroAnc a_5, j)) -
        M_blk.submatrix (e_sys N) (e_sys N) =
      (((1 : ℝ) : ℂ) • (Matrix.of fun i j => c5_U (zeroAnc a_5, i) (zeroAnc a_5, j)) -
        M_blk).submatrix (e_sys N) (e_sys N) := by
    ext i j
    simp [e_blk]
  rw [hsub, specNorm_submatrix_equiv]
  exact hbe.2

private lemma act_inv_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsUnit M) {b : EuclideanSpace ℂ ι} (hb : b ≠ 0) :
    act M⁻¹ b ≠ 0 := by
  intro h
  apply hb
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  ext i
  have h1 : (M *ᵥ (M⁻¹ *ᵥ WithLp.ofLp b)) i = 0 := by
    have hv : M⁻¹ *ᵥ WithLp.ofLp b = 0 := by
      ext j
      exact congrArg (fun v : EuclideanSpace ℂ ι => v j) h
    rw [hv, Matrix.mulVec_zero, Pi.zero_apply]
  rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec] at h1
  exact h1

private lemma projInr_pureDensity_solution {N d : ℕ} (hN : 0 < N) (_hd : 1 ≤ d)
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A)
    (M_blk : Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ) (hM_blk : IsUnit M_blk)
    (h22 : M_blk⁻¹.toBlocks₂₂ = (Real.sqrt d : ℂ) • A⁻¹)
    (hrec : ∀ bvec : Fin N → ℂ, bvec ≠ 0 →
      let v := M_blk⁻¹ *ᵥ Sum.elim (0 : Fin N × Fin N → ℂ) bvec
      (1 / 3 : ℝ) * ∑ p, ‖v p‖ ^ 2 ≤ ∑ i, ‖v (Sum.inr i)‖ ^ 2)
    (bvec : EuclideanSpace ℂ (Fin N)) (hb : bvec ≠ 0) :
    let hn_M : 0 < N * N + N := by omega
    let M := M_blk.submatrix (e_sys N) (e_sys N)
    let hM : IsUnit M := (isUnit_and_inv_submatrix (e_sys N) hM_blk).1
    let hb_M : b_M bvec ≠ 0 := b_M_ne_zero hb
    ∃ q_ideal : ℝ, 1 / 3 ≤ q_ideal ∧
      projInr (e_sys N)
        (pureDensity (linearSystemSolution hn_M M hM (b_M bvec) hb_M)) =
      (q_ideal : ℂ) • pureDensity (linearSystemSolution hN A hA bvec hb) := by
  intro hn_M M hM hb_M
  have hb_lp : WithLp.ofLp bvec ≠ 0 := fun h => hb (by ext i; exact congrArg (fun v => v i) h)
  let v := M_blk⁻¹ *ᵥ Sum.elim (0 : Fin N × Fin N → ℂ) (WithLp.ofLp bvec)
  have hMinv : M⁻¹ = M_blk⁻¹.submatrix (e_sys N) (e_sys N) :=
    (isUnit_and_inv_submatrix (e_sys N) hM_blk).2
  have hv_eq : ∀ x : Fin (N * N + N), (M⁻¹ *ᵥ WithLp.ofLp (b_M bvec)) x = v (e_sys N x) := by
    intro x
    rw [hMinv]
    simp only [v, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact Fintype.sum_equiv (e_sys N)
      (fun y => M_blk⁻¹ (e_sys N x) (e_sys N y) * b_M bvec y)
      (fun p => M_blk⁻¹ (e_sys N x) p * Sum.elim (0 : Fin N × Fin N → ℂ) (WithLp.ofLp bvec) p)
      fun y => by rw [← b_M_apply_symm bvec (e_sys N y), Equiv.symm_apply_apply]
  have hv_inr : ∀ i : Fin N, v (Sum.inr i) = (Real.sqrt d : ℂ) * (A⁻¹ *ᵥ WithLp.ofLp bvec) i := by
    intro i
    change (M_blk⁻¹ *ᵥ Sum.elim (0 : Fin N × Fin N → ℂ) (WithLp.ofLp bvec)) (Sum.inr i) = _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, Sum.elim_inr]
    have hrow : ∀ j : Fin N, M_blk⁻¹ (Sum.inr i) (Sum.inr j) =
        (Real.sqrt d : ℂ) * A⁻¹ i j := by
      intro j
      have h := congrFun (congrFun h22 i) j
      simpa [Matrix.toBlocks₂₂] using h
    simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
  have hactM_ne : act M⁻¹ (b_M bvec) ≠ 0 := act_inv_ne_zero hM hb_M
  have hactA_ne : act A⁻¹ bvec ≠ 0 := act_inv_ne_zero hA hb
  have hnormM_pos : 0 < ‖act M⁻¹ (b_M bvec)‖ := norm_pos_iff.mpr hactM_ne
  have hnormA_pos : 0 < ‖act A⁻¹ bvec‖ := norm_pos_iff.mpr hactA_ne
  have hnormM_sq : ‖act M⁻¹ (b_M bvec)‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (e_sys N)
      (fun x => ‖act M⁻¹ (b_M bvec) x‖ ^ 2) (fun p => ‖v p‖ ^ 2)
      fun x => by change ‖(M⁻¹ *ᵥ WithLp.ofLp (b_M bvec)) x‖ ^ 2 = _; rw [hv_eq x]
  have hnormA_sq : ∑ i : Fin N, ‖v (Sum.inr i)‖ ^ 2 = (d : ℝ) * ‖act A⁻¹ bvec‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖v (Sum.inr i)‖ ^ 2 = (d : ℝ) * ‖(A⁻¹ *ᵥ WithLp.ofLp bvec) i‖ ^ 2
    rw [hv_inr i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg d), Real.sq_sqrt (Nat.cast_nonneg d)]
  let r : ℝ := Real.sqrt d * ‖act A⁻¹ bvec‖ / ‖act M⁻¹ (b_M bvec)‖
  let q_ideal : ℝ := r ^ 2
  have hq_eq : q_ideal = (∑ i : Fin N, ‖v (Sum.inr i)‖ ^ 2) / (∑ p, ‖v p‖ ^ 2) := by
    dsimp [q_ideal, r]
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), hnormM_sq, hnormA_sq]
  have hq_ge : 1 / 3 ≤ q_ideal := by
    rw [hq_eq, le_div_iff₀ (by rw [← hnormM_sq]; exact sq_pos_of_pos hnormM_pos)]
    exact hrec (WithLp.ofLp bvec) hb_lp
  refine ⟨q_ideal, hq_ge, ?_⟩
  ext i j
  simp only [projInr, Matrix.of_apply, pureDensity, Matrix.smul_apply, smul_eq_mul,
    linearSystemSolution, normalizedVec, PiLp.smul_apply]
  have hcomp : ∀ k : Fin N,
      (‖act M⁻¹ (b_M bvec)‖⁻¹ : ℂ) * WithLp.ofLp (act M⁻¹ (b_M bvec)) ((e_sys N).symm (Sum.inr k)) =
      (r : ℂ) * ((‖act A⁻¹ bvec‖⁻¹ : ℂ) * WithLp.ofLp (act A⁻¹ bvec) k) := by
    intro k
    change (‖act M⁻¹ (b_M bvec)‖⁻¹ : ℂ) * (M⁻¹ *ᵥ WithLp.ofLp (b_M bvec)) ((e_sys N).symm (Sum.inr k)) =
      (r : ℂ) * ((‖act A⁻¹ bvec‖⁻¹ : ℂ) * (A⁻¹ *ᵥ WithLp.ofLp bvec) k)
    rw [hv_eq, Equiv.apply_symm_apply, hv_inr k]
    have hM0 : (‖act M⁻¹ (b_M bvec)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnormM_pos.ne'
    have hA0 : (‖act A⁻¹ bvec‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnormA_pos.ne'
    dsimp [r]
    push_cast
    field_simp [hM0, hA0]
  change (((‖act M⁻¹ (b_M bvec)‖⁻¹ : ℝ) : ℂ) * WithLp.ofLp (act M⁻¹ (b_M bvec)) ((e_sys N).symm (Sum.inr i))) *
      starRingEnd ℂ (((‖act M⁻¹ (b_M bvec)‖⁻¹ : ℝ) : ℂ) * WithLp.ofLp (act M⁻¹ (b_M bvec)) ((e_sys N).symm (Sum.inr j))) =
    (q_ideal : ℂ) *
      ((((‖act A⁻¹ bvec‖⁻¹ : ℝ) : ℂ) * WithLp.ofLp (act A⁻¹ bvec) i) *
        starRingEnd ℂ (((‖act A⁻¹ bvec‖⁻¹ : ℝ) : ℂ) * WithLp.ofLp (act A⁻¹ bvec) j))
  push_cast
  rw [hcomp i, hcomp j, map_mul, Complex.conj_ofReal]
  dsimp [q_ideal]
  push_cast
  ring

/-! ## Section 3: Circuit and `QueryProgram` Compilation onto `Fin (I_6 * 2)` -/

private def eIOf (I_6 : ℕ) : Fin (I_6 * 2) ≃ Fin I_6 × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin I_6)) finTwoEquiv)

private def liftRho {I_6 : ℕ} (ρ : Matrix (Fin I_6) (Fin I_6) ℂ) :
    Matrix (Fin (I_6 * 2)) (Fin (I_6 * 2)) ℂ :=
  (Matrix.kronecker ρ (pureDensity (ket false))).submatrix (eIOf I_6) (eIOf I_6)

private lemma liftRho_zero (I_6 : ℕ) : liftRho (0 : Matrix (Fin I_6) (Fin I_6) ℂ) = 0 := by
  ext x y; simp [liftRho]

private lemma liftRho_add {I_6 : ℕ} (A B : Matrix (Fin I_6) (Fin I_6) ℂ) :
    liftRho (A + B) = liftRho A + liftRho B := by
  ext x y; simp [liftRho, add_mul]

private lemma liftRho_trace {I_6 : ℕ} (A : Matrix (Fin I_6) (Fin I_6) ℂ) :
    (liftRho A).trace = A.trace := by
  simp only [liftRho, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv (eIOf I_6).symm
      (fun p : Fin I_6 × Bool =>
        (Matrix.kronecker A (pureDensity (ket false))) (eIOf I_6 ((eIOf I_6).symm p))
          (eIOf I_6 ((eIOf I_6).symm p)))
      (fun q : Fin (I_6 * 2) =>
        (Matrix.kronecker A (pureDensity (ket false))) (eIOf I_6 q) (eIOf I_6 q))
      (fun _ => rfl),
    Fintype.sum_prod_type]
  simp [pureDensity, ket]

private def PreservesFalseSlice {I_6 : ℕ} (X : Matrix (Fin (I_6 * 2)) (Fin (I_6 * 2)) ℂ)
    (A : Matrix (Fin I_6) (Fin I_6) ℂ) : Prop :=
  ∀ s₁ a₁ s₂, (X.submatrix (eIOf I_6).symm (eIOf I_6).symm) (s₁, a₁) (s₂, false) =
    if a₁ = false then A s₁ s₂ else 0

private lemma preservesFalseSlice_one (I_6 : ℕ) :
    PreservesFalseSlice (1 : Matrix (Fin (I_6 * 2)) (Fin (I_6 * 2)) ℂ) 1 := by
  intro s₁ a₁ s₂
  simp only [Matrix.submatrix_apply, Matrix.one_apply, Equiv.symm_apply_eq]
  cases a₁ <;> simp

private lemma preservesFalseSlice_mul {I_6 : ℕ}
    {X Y : Matrix (Fin (I_6 * 2)) (Fin (I_6 * 2)) ℂ} {A B : Matrix (Fin I_6) (Fin I_6) ℂ}
    (hX : PreservesFalseSlice X A) (hY : PreservesFalseSlice Y B) :
    PreservesFalseSlice (X * Y) (A * B) := by
  intro s₁ a₁ s₂
  rw [show ((X * Y).submatrix (eIOf I_6).symm (eIOf I_6).symm) =
      X.submatrix (eIOf I_6).symm (eIOf I_6).symm *
      Y.submatrix (eIOf I_6).symm (eIOf I_6).symm from
    (Matrix.submatrix_mul_equiv X Y (eIOf I_6).symm (eIOf I_6).symm (eIOf I_6).symm).symm]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hcollapse : ∀ s' : Fin I_6,
      (∑ b : Bool, X.submatrix (eIOf I_6).symm (eIOf I_6).symm (s₁, a₁) (s', b) *
          Y.submatrix (eIOf I_6).symm (eIOf I_6).symm (s', b) (s₂, false)) =
        (if a₁ = false then A s₁ s' else 0) * B s' s₂ := by
    intro s'
    rw [Fintype.sum_bool, hY s' true s₂, hY s' false s₂, hX s₁ a₁ s']
    simp
  simp_rw [hcollapse]
  cases a₁
  · simp [Matrix.mul_apply]
  · simp

private lemma preservesFalseSlice_conjSuperop {I_6 : ℕ}
    {X : Matrix (Fin (I_6 * 2)) (Fin (I_6 * 2)) ℂ} {A : Matrix (Fin I_6) (Fin I_6) ℂ}
    (hX : PreservesFalseSlice X A) (ρ : Matrix (Fin I_6) (Fin I_6) ℂ) :
    conjSuperop X (liftRho ρ) = liftRho (conjSuperop A ρ) := by
  apply Matrix.ext
  intro x y
  rcases hxe : eIOf I_6 x with ⟨s₁, a₁⟩
  rcases hye : eIOf I_6 y with ⟨s₂, a₂⟩
  have hx : x = (eIOf I_6).symm (s₁, a₁) := by rw [← hxe, Equiv.symm_apply_apply]
  have hy : y = (eIOf I_6).symm (s₂, a₂) := by rw [← hye, Equiv.symm_apply_apply]
  rw [hx, hy]
  change (X * liftRho ρ * Xᴴ).submatrix (eIOf I_6).symm (eIOf I_6).symm (s₁, a₁) (s₂, a₂) = _
  have hmul : (X * liftRho ρ * Xᴴ).submatrix (eIOf I_6).symm (eIOf I_6).symm =
      X.submatrix (eIOf I_6).symm (eIOf I_6).symm *
      (Matrix.kronecker ρ (pureDensity (ket false))) *
      (X.submatrix (eIOf I_6).symm (eIOf I_6).symm)ᴴ := by
    rw [← Matrix.submatrix_mul_equiv (X * liftRho ρ) Xᴴ
        (eIOf I_6).symm (eIOf I_6).symm (eIOf I_6).symm,
      ← Matrix.submatrix_mul_equiv X (liftRho ρ)
        (eIOf I_6).symm (eIOf I_6).symm (eIOf I_6).symm]
    simp only [liftRho, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
    rfl
  rw [hmul, Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ s' : Fin I_6,
      (∑ b' : Bool,
        (X.submatrix (eIOf I_6).symm (eIOf I_6).symm *
          Matrix.kronecker ρ (pureDensity (ket false))) (s₁, a₁) (s', b') *
        (X.submatrix (eIOf I_6).symm (eIOf I_6).symm)ᴴ (s', b') (s₂, a₂)) =
      (if a₁ = false then ∑ u : Fin I_6, A s₁ u * ρ u s' else 0) *
        (if a₂ = false then star (A s₂ s') else 0) := by
    intro s'
    rw [Fintype.sum_bool]
    have hL : ∀ b' : Bool,
        (X.submatrix (eIOf I_6).symm (eIOf I_6).symm *
          Matrix.kronecker ρ (pureDensity (ket false))) (s₁, a₁) (s', b') =
        if b' = false then (if a₁ = false then ∑ u : Fin I_6, A s₁ u * ρ u s' else 0) else 0 := by
      intro b'
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hterm : ∀ u : Fin I_6,
          (∑ c : Bool, X.submatrix (eIOf I_6).symm (eIOf I_6).symm (s₁, a₁) (u, c) *
            Matrix.kronecker ρ (pureDensity (ket false)) (u, c) (s', b')) =
          if b' = false then (if a₁ = false then A s₁ u * ρ u s' else 0) else 0 := by
        intro u
        rw [Fintype.sum_bool]
        have hXu := hX s₁ a₁ u
        simp only [Matrix.submatrix_apply] at hXu
        cases b'
        · simp [pureDensity, Matrix.of_apply, ket, PiLp.single_apply]
          rw [hXu]
          cases a₁ <;> simp
        · simp [pureDensity, ket, PiLp.single_apply]
      simp_rw [hterm]
      cases b' <;> cases a₁ <;> simp
    rw [hL false, hL true]
    simp_rw [Matrix.conjTranspose_apply]
    rw [hX s₂ a₂ s']
    cases a₁ <;> cases a₂ <;> simp
  simp_rw [h1]
  cases a₁ <;> cases a₂ <;>
    simp [liftRho, conjSuperop, Matrix.mul_apply, pureDensity, ket,
      PiLp.single_apply, Finset.sum_mul]

private def liftKnownU {I_6 : ℕ} (U : Matrix (Fin I_6) (Fin I_6) ℂ) :
    Matrix (Fin (I_6 * 2)) (Fin (I_6 * 2)) ℂ :=
  (Matrix.kronecker U (1 : Matrix Bool Bool ℂ)).submatrix (eIOf I_6) (eIOf I_6)

private lemma liftKnownU_mem_unitary {I_6 : ℕ} {U : Matrix (Fin I_6) (Fin I_6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin I_6) ℂ) :
    liftKnownU U ∈ Matrix.unitaryGroup (Fin (I_6 * 2)) ℂ :=
  submatrix_mem_unitary _ (kronecker_mem_unitary hU (one_mem _))

private lemma liftKnownU_preserves {I_6 : ℕ} (U : Matrix (Fin I_6) (Fin I_6) ℂ) :
    PreservesFalseSlice (liftKnownU U) U := by
  intro s₁ a₁ s₂
  simp only [liftKnownU, Matrix.submatrix_apply, Equiv.apply_symm_apply, kronecker_apply']
  cases a₁ <;> simp

private def togMat {I_6 : ℕ} (p : Fin I_6 → Bool) :
    Matrix (Fin (I_6 * 2)) (Fin (I_6 * 2)) ℂ :=
  (Matrix.of fun q₁ q₂ : Fin I_6 × Bool =>
    if q₁ = (q₂.1, xor q₂.2 (p q₂.1)) then 1 else 0).submatrix (eIOf I_6) (eIOf I_6)

private lemma togMat_mem_unitary {I_6 : ℕ} (p : Fin I_6 → Bool) :
    togMat p ∈ Matrix.unitaryGroup (Fin (I_6 * 2)) ℂ := by
  refine submatrix_mem_unitary _ ?_
  let f : Equiv.Perm (Fin I_6 × Bool) :=
    { toFun := fun q => (q.1, xor q.2 (p q.1))
      invFun := fun q => (q.1, xor q.2 (p q.1))
      left_inv := fun q => by rcases q with ⟨s, b⟩; cases b <;> cases p s <;> simp
      right_inv := fun q => by rcases q with ⟨s, b⟩; cases b <;> cases p s <;> simp }
  exact permMat_mem_unitary f

private def condOp {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (cond : α → Bool) (U : Matrix ι ι ℂ) : Matrix (α × ι) (α × ι) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (if cond p.1 then U p.2 q.2 else (1 : Matrix ι ι ℂ) p.2 q.2) else 0

private def boolPairEquiv : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

private def cqueryLayout {N b w I_6 w_rem m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k_tgt : Fin 5)
    (e_step : Fin I_6 ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_rem))
    (eα : α ≃ Fin m) :
    Fin (I_6 * 2) ≃ Bool × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin (m * w_rem)) :=
  (eIOf I_6).trans
    ((Equiv.prodCongr e_step (Equiv.refl Bool)).trans
      ⟨fun ⟨⟨a, r, wh⟩, anc⟩ => (anc, r, finProdFinEquiv (eα a, wh)),
       fun ⟨anc, r, mw⟩ =>
         let p := finProdFinEquiv.symm mw
         ((eα.symm p.1, r, p.2), anc),
       fun ⟨⟨a, r, wh⟩, anc⟩ => by simp,
       fun ⟨anc, r, mw⟩ => by
         dsimp
         rw [eα.apply_symm_apply, finProdFinEquiv.apply_symm_apply]⟩)

private def cqueryOnCond {N b w I_6 w_rem m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k_tgt : Fin 5) (adj : Bool)
    (e_step : Fin I_6 ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_rem))
    (eα : α ≃ Fin m) (cond : α → Bool) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_6 * 2)) :=
  let tog : Matrix.unitaryGroup (Fin (I_6 * 2)) ℂ :=
    ⟨togMat (fun s => cond (e_step s).1), togMat_mem_unitary _⟩
  [.known tog, .controlledQuery k_tgt rfl adj (m * w_rem) (cqueryLayout k_tgt e_step eα), .known tog]

private lemma cqueryOnCond_preserves {N b w I_6 w_rem m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (k_tgt : Fin 5) (adj : Bool)
    (e_step : Fin I_6 ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_rem))
    (eα : α ≃ Fin m) (cond : α → Bool) :
    PreservesFalseSlice
      ((cqueryOnCond k_tgt adj e_step eα cond).unitary O)
      ((condOp cond (Matrix.kronecker (if adj then star (O k_tgt) else O k_tgt)
        (1 : Matrix (Fin w_rem) (Fin w_rem) ℂ))).submatrix e_step e_step) := by
  intro s₁ a₁ s₂
  set U := (if adj then star (O k_tgt) else O k_tgt)
  set p : Fin I_6 → Bool := fun s => cond (e_step s).1
  set layout_new := cqueryLayout k_tgt e_step eα
  set Q := (controlled (Matrix.kronecker U (1 : Matrix (Fin (m * w_rem)) (Fin (m * w_rem)) ℂ))).submatrix
    layout_new layout_new
  set T := togMat p
  have hunit : (cqueryOnCond k_tgt adj e_step eα cond).unitary O = T * Q * T := by
    simp [cqueryOnCond, FiniteOracleCircuit.unitary, FiniteOracleStep.mat, U, Q, T, p,
      layout_new, Matrix.mul_assoc]
  rw [hunit]
  have hsub : ((T * Q * T).submatrix (eIOf I_6).symm (eIOf I_6).symm) =
      T.submatrix (eIOf I_6).symm (eIOf I_6).symm *
      Q.submatrix (eIOf I_6).symm (eIOf I_6).symm *
      T.submatrix (eIOf I_6).symm (eIOf I_6).symm := by
    rw [← Matrix.submatrix_mul_equiv (T * Q) T (eIOf I_6).symm (eIOf I_6).symm (eIOf I_6).symm,
      ← Matrix.submatrix_mul_equiv T Q (eIOf I_6).symm (eIOf I_6).symm (eIOf I_6).symm]
  rw [hsub, Matrix.mul_apply, Fintype.sum_prod_type]
  have hright : ∀ u b',
      (T.submatrix (eIOf I_6).symm (eIOf I_6).symm) (u, b') (s₂, false) =
        if u = s₂ ∧ b' = p s₂ then 1 else 0 := fun u b' => by
    simp [T, togMat, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  have hmid : ∀ u,
      (∑ b' : Bool,
        (T.submatrix (eIOf I_6).symm (eIOf I_6).symm *
          Q.submatrix (eIOf I_6).symm (eIOf I_6).symm) (s₁, a₁) (u, b') *
        (T.submatrix (eIOf I_6).symm (eIOf I_6).symm) (u, b') (s₂, false)) =
      if u = s₂ then
        (T.submatrix (eIOf I_6).symm (eIOf I_6).symm *
          Q.submatrix (eIOf I_6).symm (eIOf I_6).symm) (s₁, a₁) (s₂, p s₂)
      else 0 := fun u => by
    rw [Fintype.sum_bool]
    simp_rw [hright]
    by_cases hus : u = s₂
    · subst hus; cases p u <;> simp
    · simp [hus]
  simp_rw [hmid, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hleft : ∀ u b',
      (T.submatrix (eIOf I_6).symm (eIOf I_6).symm) (s₁, a₁) (u, b') =
        if u = s₁ ∧ b' = xor a₁ (p s₁) then 1 else 0 := fun u b' => by
    simp only [T, togMat, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.of_apply,
      Prod.mk.injEq]
    by_cases hus : s₁ = u
    · subst hus
      have hxor : a₁ = xor b' (p s₁) ↔ b' = xor a₁ (p s₁) := by
        cases a₁ <;> cases b' <;> cases p s₁ <;> decide
      simp [hxor]
    · simp [hus, eq_comm]
  have hmid2 : ∀ u,
      (∑ b' : Bool,
        (T.submatrix (eIOf I_6).symm (eIOf I_6).symm) (s₁, a₁) (u, b') *
        (Q.submatrix (eIOf I_6).symm (eIOf I_6).symm) (u, b') (s₂, p s₂)) =
      if u = s₁ then
        (Q.submatrix (eIOf I_6).symm (eIOf I_6).symm) (s₁, xor a₁ (p s₁)) (s₂, p s₂)
      else 0 := fun u => by
    rw [Fintype.sum_bool]
    simp_rw [hleft]
    by_cases hus : u = s₁
    · subst hus; cases xor a₁ (p u) <;> simp
    · simp [hus]
  simp_rw [hmid2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hQ_eval : (Q.submatrix (eIOf I_6).symm (eIOf I_6).symm) (s₁, xor a₁ (p s₁)) (s₂, p s₂) =
      if xor a₁ (p s₁) = p s₂ then
        (if p s₂ then
          if (e_step s₁).1 = (e_step s₂).1 ∧ (e_step s₁).2.2 = (e_step s₂).2.2 then
            U (e_step s₁).2.1 (e_step s₂).2.1 else 0
        else if (e_step s₁).1 = (e_step s₂).1 ∧ (e_step s₁).2.1 = (e_step s₂).2.1 ∧
            (e_step s₁).2.2 = (e_step s₂).2.2 then 1 else 0)
      else 0 := by
    simp only [Q, Matrix.submatrix_apply]
    have hl_eval : ∀ s b, layout_new ((eIOf I_6).symm (s, b)) =
        (b, (e_step s).2.1, finProdFinEquiv (eα (e_step s).1, (e_step s).2.2)) := by
      intro s b
      dsimp [layout_new, cqueryLayout]
      rw [(eIOf I_6).apply_symm_apply]
      rcases h : e_step s with ⟨a, r, wh⟩
      simp [h]
    rw [hl_eval s₁ (xor a₁ (p s₁)), hl_eval s₂ (p s₂)]
    simp only [controlled, Matrix.of_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Matrix.one_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, eα.injective.eq_iff]
    by_cases hctrl : xor a₁ (p s₁) = p s₂
    · rw [if_pos hctrl, hctrl]
      by_cases hp : p s₂
      · rw [if_pos hp, if_pos hp]
        by_cases ha : (e_step s₁).1 = (e_step s₂).1 <;>
          by_cases hw : (e_step s₁).2.2 = (e_step s₂).2.2 <;> simp [ha, hw]
      · rw [if_neg hp, if_neg hp]
        by_cases ha : (e_step s₁).1 = (e_step s₂).1 <;>
          by_cases hr : (e_step s₁).2.1 = (e_step s₂).2.1 <;>
          by_cases hw : (e_step s₁).2.2 = (e_step s₂).2.2 <;> simp [ha, hr, hw]
    · simp [hctrl]
  rw [hQ_eval]
  simp only [Matrix.submatrix_apply, condOp, Matrix.of_apply, Matrix.one_apply]
  by_cases ha12 : (e_step s₁).1 = (e_step s₂).1
  · have hp_eq : p s₁ = p s₂ := by simp [p, ha12]
    rw [hp_eq]
    cases a₁
    · simp only [Bool.false_xor, if_true]
      cases hc : cond (e_step s₂).1
      · have hp2 : p s₂ = false := by simp [p, hc]
        simp only [ha12, hp2, hc, Bool.false_eq_true, if_false, true_and]
        by_cases hr : (e_step s₁).2.1 = (e_step s₂).2.1 <;>
          by_cases hw : (e_step s₁).2.2 = (e_step s₂).2.2 <;>
          simp [hr, hw, Prod.ext_iff]
      · have hp2 : p s₂ = true := by simp [p, hc]
        by_cases hw : (e_step s₁).2.2 = (e_step s₂).2.2 <;>
          simp [ha12, hp2, hc, hw, Matrix.one_apply]
    · simp
  · simp only [ha12, false_and, ↓reduceIte]
    split_ifs <;> rfl

private def stepWeight {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (weight : Fin r → ℕ) : FiniteOracleStep J ctl I → ℕ
  | .known _ => 0
  | .query k _ _ _ => weight k
  | .controlledQuery k _ _ _ _ => weight k

private def stepAdj {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I] :
    FiniteOracleStep J ctl I → FiniteOracleStep J ctl I
  | .known U => .known (star U)
  | .query k adj w l => .query k (!adj) w l
  | .controlledQuery k hk adj w l => .controlledQuery k hk (!adj) w l

private lemma controlled_conjTranspose {κ : Type*} [DecidableEq κ] (U : Matrix κ κ ℂ) :
    (controlled U)ᴴ = controlled (Uᴴ) := by
  ext ⟨bp, xp⟩ ⟨bq, xq⟩
  rw [Matrix.conjTranspose_apply]
  by_cases h : bp = bq
  · subst h
    cases bp
    · by_cases hx : xp = xq
      · subst hx; simp [controlled, Matrix.conjTranspose_apply]
      · simp [controlled, Matrix.conjTranspose_apply, hx, Ne.symm hx]
    · simp [controlled, Matrix.conjTranspose_apply]
  · simp [controlled, h, Ne.symm h]

private lemma kronecker_one_conjTranspose {α : Type*} [DecidableEq α] (w : ℕ)
    (U : Matrix α α ℂ) :
    (Matrix.kronecker U (1 : Matrix (Fin w) (Fin w) ℂ))ᴴ =
      Matrix.kronecker Uᴴ (1 : Matrix (Fin w) (Fin w) ℂ) := by
  ext ⟨ap, wp⟩ ⟨aq, wq⟩
  rw [Matrix.conjTranspose_apply, kronecker_apply', kronecker_apply', Matrix.conjTranspose_apply]
  by_cases hw : wp = wq
  · subst hw; simp
  · simp [hw, Ne.symm hw]

private lemma stepAdj_mat {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (s : FiniteOracleStep J ctl I) :
    (stepAdj s).mat O = (s.mat O)ᴴ := by
  cases s with
  | known U =>
      change ((star U : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) = (U : Matrix I I ℂ)ᴴ
      simp [Matrix.star_eq_conjTranspose]
  | query k adj w l =>
      simp only [stepAdj, FiniteOracleStep.mat, Matrix.conjTranspose_submatrix,
        kronecker_one_conjTranspose]
      cases adj <;> simp [Matrix.star_eq_conjTranspose]
  | controlledQuery k hk adj w l =>
      simp only [stepAdj, FiniteOracleStep.mat, Matrix.conjTranspose_submatrix,
        controlled_conjTranspose, kronecker_one_conjTranspose]
      cases adj <;> simp [Matrix.star_eq_conjTranspose]

private def circuitAdj {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J ctl I) : FiniteOracleCircuit J ctl I :=
  c.reverse.map stepAdj

private lemma list_prod_conjTranspose {I : Type*} [Fintype I] [DecidableEq I]
    (l : List (Matrix I I ℂ)) :
    (l.reverse.prod)ᴴ = (l.map Matrix.conjTranspose).prod := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, Matrix.conjTranspose_mul]

private lemma circuitAdj_unitary {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    (circuitAdj c).unitary O = (c.unitary O)ᴴ := by
  unfold circuitAdj FiniteOracleCircuit.unitary
  rw [list_prod_conjTranspose, List.map_map, List.map_reverse, List.reverse_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => stepAdj_mat O s

private lemma stepAdj_queryCount_pred {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (k : Fin r) (s : FiniteOracleStep J ctl I) :
    (match stepAdj s with
      | .known _ => false
      | .query j _ _ _ => decide (j = k)
      | .controlledQuery j _ _ _ _ => decide (j = k)) =
    (match s with
      | .known _ => false
      | .query j _ _ _ => decide (j = k)
      | .controlledQuery j _ _ _ _ => decide (j = k)) := by
  cases s <;> rfl

private lemma circuitAdj_queryCount {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J ctl I) (k : Fin r) :
    (circuitAdj c).queryCount k = c.queryCount k := by
  unfold circuitAdj FiniteOracleCircuit.queryCount
  rw [List.countP_map, List.countP_reverse]
  refine List.countP_congr fun s _ => ?_
  simp only [Function.comp_apply]
  exact iff_of_eq (congrArg (· = true) (stepAdj_queryCount_pred k s))

private lemma circuit_weight_eq_matrixQueries {N b w : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) I) :
    (c.map (stepWeight (fun k : Fin 5 => if k = 4 then 0 else 1))).sum = matrixQueries c := by
  induction c with
  | nil => simp [matrixQueries, FiniteOracleCircuit.queryCount]
  | cons s cs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hqc : ∀ k : Fin 5,
          FiniteOracleCircuit.queryCount (s :: cs) k =
            (match s with
              | .known _ => 0
              | .query j _ _ _ => if j = k then 1 else 0
              | .controlledQuery j _ _ _ _ => if j = k then 1 else 0) +
              FiniteOracleCircuit.queryCount cs k := by
        intro k
        simp only [FiniteOracleCircuit.queryCount, List.countP_cons]
        cases s <;> simp [Nat.add_comm]
      unfold matrixQueries
      rw [hqc 0, hqc 1, hqc 2, hqc 3]
      cases s with
      | known _ => simp [stepWeight]
      | query j _ _ _ => fin_cases j <;> simp [stepWeight] <;> omega
      | controlledQuery j _ _ _ _ => fin_cases j <;> simp [stepWeight] <;> omega

private lemma finiteOracleCircuit_unitary_append {r : ℕ} {J : Fin r → Type}
    [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool}
    {I : Type} [Fintype I] [DecidableEq I]
    (c₁ c₂ : FiniteOracleCircuit J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    FiniteOracleCircuit.unitary (c₁ ++ c₂) O =
      FiniteOracleCircuit.unitary c₂ O * FiniteOracleCircuit.unitary c₁ O := by
  simp [FiniteOracleCircuit.unitary, List.map_append, List.reverse_append, List.prod_append]

private lemma preservesFalseSlice_flatMap {N b w : ℕ} {I_tgt : Type} [Fintype I_tgt] [DecidableEq I_tgt]
    {I_6 : ℕ}
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (l : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) I_tgt)
    (f : FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true) I_tgt →
      FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_6 * 2)))
    (G : Matrix I_tgt I_tgt ℂ → Matrix (Fin I_6) (Fin I_6) ℂ)
    (hG1 : G 1 = 1) (hGmul : ∀ A B, G (A * B) = G A * G B)
    (hstep : ∀ s ∈ l, PreservesFalseSlice (FiniteOracleCircuit.unitary (f s) O) (G (s.mat O))) :
    PreservesFalseSlice (FiniteOracleCircuit.unitary (l.flatMap f) O) (G (FiniteOracleCircuit.unitary l O)) := by
  induction l with
  | nil =>
      simp only [List.flatMap_nil, FiniteOracleCircuit.unitary, List.map_nil, List.reverse_nil,
        List.prod_nil, hG1]
      exact preservesFalseSlice_one I_6
  | cons s ss ih =>
      rw [List.flatMap_cons, finiteOracleCircuit_unitary_append]
      have hss : FiniteOracleCircuit.unitary (s :: ss) O =
          FiniteOracleCircuit.unitary ss O * s.mat O := by
        simp [FiniteOracleCircuit.unitary, List.prod_append]
      rw [hss, hGmul]
      exact preservesFalseSlice_mul
        (ih fun t ht => hstep t (List.mem_cons_of_mem s ht))
        (hstep s List.mem_cons_self)

private def c5UncontrolledEquiv {N b w a_5 I_6 w_step w_s : ℕ} {k : Fin 5}
    (layout_step : Fin I_6 ≃ (Qubits a_5 × Fin (N * N + N)) × Fin w_step)
    (layout_s : Qubits a_5 × (Fin N × Fin N ⊕ Fin N) ≃ OptimalQLSP.OracleRegisters N b w k × Fin w_s) :
    Fin (I_6 * 2) ≃ OptimalQLSP.OracleRegisters N b w k × Fin (w_s * (w_step * 2)) :=
  let e_blk := Equiv.prodCongr (Equiv.refl (Qubits a_5)) (e_sys N)
  (eIOf I_6).trans
    ((Equiv.prodCongr (layout_step.trans (Equiv.prodCongr (e_blk.trans layout_s) (Equiv.refl (Fin w_step))))
      (Equiv.refl Bool)).trans
      ⟨fun ⟨⟨⟨reg, ws⟩, wh⟩, anc⟩ => (reg, finProdFinEquiv (ws, finProdFinEquiv (wh, finTwoEquiv.symm anc))),
       fun ⟨reg, f3⟩ =>
         let p := finProdFinEquiv.symm f3
         let q := finProdFinEquiv.symm p.2
         (((reg, p.1), q.1), finTwoEquiv q.2),
       fun ⟨⟨⟨reg, ws⟩, wh⟩, anc⟩ => by
         dsimp only
         simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply],
       fun ⟨reg, f3⟩ => by
         dsimp only
         simp only [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply]⟩)

private def c5UncontrolledCtrlEquiv {N b w a_5 I_6 w_step w_s : ℕ} {k : Fin 5}
    (layout_step : Fin I_6 ≃ (Qubits a_5 × Fin (N * N + N)) × Fin w_step)
    (layout_s : Qubits a_5 × (Fin N × Fin N ⊕ Fin N) ≃
      Bool × (OptimalQLSP.OracleRegisters N b w k × Fin w_s)) :
    Fin (I_6 * 2) ≃ Bool × (OptimalQLSP.OracleRegisters N b w k × Fin (w_s * (w_step * 2))) :=
  let e_blk := Equiv.prodCongr (Equiv.refl (Qubits a_5)) (e_sys N)
  (eIOf I_6).trans
    ((Equiv.prodCongr (layout_step.trans (Equiv.prodCongr (e_blk.trans layout_s) (Equiv.refl (Fin w_step))))
      (Equiv.refl Bool)).trans
      ⟨fun ⟨⟨⟨c, ⟨reg, ws⟩⟩, wh⟩, anc⟩ =>
        (c, reg, finProdFinEquiv (ws, finProdFinEquiv (wh, finTwoEquiv.symm anc))),
       fun ⟨c, reg, f3⟩ =>
         let p := finProdFinEquiv.symm f3
         let q := finProdFinEquiv.symm p.2
         (((c, (reg, p.1)), q.1), finTwoEquiv q.2),
       fun ⟨⟨⟨c, ⟨reg, ws⟩⟩, wh⟩, anc⟩ => by
         dsimp only
         simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply],
       fun ⟨c, reg, f3⟩ => by
         dsimp only
         simp only [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply]⟩)

private lemma known_lift_mem_unitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {I_6 w_step : ℕ}
    (e : α ≃ β) (layout_step : Fin I_6 ≃ α × Fin w_step)
    (U : Matrix.unitaryGroup β ℂ) :
    ((Matrix.kronecker ((U : Matrix β β ℂ).submatrix e e)
      (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step) ∈
      Matrix.unitaryGroup (Fin I_6) ℂ :=
  submatrix_mem_unitary layout_step
    (kronecker_mem_unitary (submatrix_mem_unitary e U.prop)
      (one_mem (Matrix.unitaryGroup (Fin w_step) ℂ)))

private lemma known_ctl_lift_mem_unitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {I_6 w_step : ℕ}
    (e : α ≃ β) (layout_step : Fin I_6 ≃ Bool × (α × Fin w_step))
    (U : Matrix.unitaryGroup β ℂ) :
    ((controlled (Matrix.kronecker ((U : Matrix β β ℂ).submatrix e e)
      (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step) ∈
      Matrix.unitaryGroup (Fin I_6) ℂ :=
  submatrix_mem_unitary layout_step
    (controlled_mem_unitary
      (kronecker_mem_unitary (submatrix_mem_unitary e U.prop)
        (one_mem (Matrix.unitaryGroup (Fin w_step) ℂ))))

private def compileC5StepUncontrolled {N b w a_5 I_6 w_step : ℕ}
    (layout_step : Fin I_6 ≃ (Qubits a_5 × Fin (N * N + N)) × Fin w_step) :
    FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)) →
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_6 * 2))
  | .known U =>
      let e_blk := Equiv.prodCongr (Equiv.refl (Qubits a_5)) (e_sys N)
      [.known ⟨liftKnownU _, liftKnownU_mem_unitary (known_lift_mem_unitary e_blk layout_step U)⟩]
  | .query k adj_s w_s layout_s =>
      [.query k adj_s (w_s * (w_step * 2)) (c5UncontrolledEquiv layout_step layout_s)]
  | .controlledQuery k hk adj_s w_s layout_s =>
      [.controlledQuery k hk adj_s (w_s * (w_step * 2)) (c5UncontrolledCtrlEquiv layout_step layout_s)]

private lemma compileC5StepUncontrolled_weight {N b w a_5 I_6 w_step : ℕ}
    (layout_step : Fin I_6 ≃ (Qubits a_5 × Fin (N * N + N)) × Fin w_step)
    (s : FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)))
    (weight : Fin 5 → ℕ) :
    ((compileC5StepUncontrolled layout_step s).map (stepWeight weight)).sum = stepWeight weight s := by
  cases s <;> simp [compileC5StepUncontrolled, stepWeight]

private lemma compileC5StepUncontrolled_preserves {N b w a_5 I_6 w_step : ℕ}
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (layout_step : Fin I_6 ≃ (Qubits a_5 × Fin (N * N + N)) × Fin w_step)
    (s : FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N))) :
    let e_blk := Equiv.prodCongr (Equiv.refl (Qubits a_5)) (e_sys N)
    PreservesFalseSlice
      (FiniteOracleCircuit.unitary (compileC5StepUncontrolled layout_step s) O)
      ((Matrix.kronecker ((s.mat O).submatrix e_blk e_blk)
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step) := by
  intro e_blk
  cases s with
  | known U =>
      simpa only [compileC5StepUncontrolled, FiniteOracleCircuit.unitary, FiniteOracleStep.mat,
        List.reverse_singleton, List.map_singleton, List.prod_singleton] using
        liftKnownU_preserves ((Matrix.kronecker ((U : Matrix _ _ ℂ).submatrix e_blk e_blk)
          (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step)
  | query k adj_s w_s layout_s =>
      intro s₁ a₁ s₂
      simp only [compileC5StepUncontrolled, FiniteOracleCircuit.unitary, List.reverse_singleton,
        List.map_singleton, List.prod_singleton, FiniteOracleStep.mat, Matrix.submatrix_apply]
      rcases hl1 : layout_step s₁ with ⟨b1, wh1⟩
      rcases hl2 : layout_step s₂ with ⟨b2, wh2⟩
      rcases hs1 : layout_s (e_blk b1) with ⟨r1, ws1⟩
      rcases hs2 : layout_s (e_blk b2) with ⟨r2, ws2⟩
      have he1 : c5UncontrolledEquiv layout_step layout_s ((eIOf I_6).symm (s₁, a₁)) =
          (r1, finProdFinEquiv (ws1, finProdFinEquiv (wh1, finTwoEquiv.symm a₁))) := by
        simp [e_blk] at hs1; simp [c5UncontrolledEquiv, hl1, hs1]
      have he2 : c5UncontrolledEquiv layout_step layout_s ((eIOf I_6).symm (s₂, false)) =
          (r2, finProdFinEquiv (ws2, finProdFinEquiv (wh2, finTwoEquiv.symm false))) := by
        simp [e_blk] at hs2; simp [c5UncontrolledEquiv, hl2, hs2]
      rw [he1, he2]
      simp only [kronecker_apply', Matrix.one_apply, finProdFinEquiv.injective.eq_iff,
        Prod.mk.injEq, (finTwoEquiv.symm).injective.eq_iff]
      cases a₁
      · simp only [↓reduceIte, and_true, e_blk, Equiv.prodCongr_apply]
        change _ = (if adj_s then star (O k) else O k) (layout_s (e_blk b1)).1 (layout_s (e_blk b2)).1 *
          (if (layout_s (e_blk b1)).2 = (layout_s (e_blk b2)).2 then 1 else 0) *
          (if wh1 = wh2 then 1 else 0)
        rw [hs1, hs2]
        by_cases hw : ws1 = ws2 <;> by_cases hwh : wh1 = wh2 <;> simp [hw, hwh]
      · simp
  | controlledQuery k hk adj_s w_s layout_s =>
      intro s₁ a₁ s₂
      simp only [compileC5StepUncontrolled, FiniteOracleCircuit.unitary, List.reverse_singleton,
        List.map_singleton, List.prod_singleton, FiniteOracleStep.mat, Matrix.submatrix_apply]
      rcases hl1 : layout_step s₁ with ⟨b1, wh1⟩
      rcases hl2 : layout_step s₂ with ⟨b2, wh2⟩
      rcases hs1 : layout_s (e_blk b1) with ⟨c1, r1, ws1⟩
      rcases hs2 : layout_s (e_blk b2) with ⟨c2, r2, ws2⟩
      have he1 : c5UncontrolledCtrlEquiv layout_step layout_s ((eIOf I_6).symm (s₁, a₁)) =
          (c1, r1, finProdFinEquiv (ws1, finProdFinEquiv (wh1, finTwoEquiv.symm a₁))) := by
        simp [e_blk] at hs1; simp [c5UncontrolledCtrlEquiv, hl1, hs1]
      have he2 : c5UncontrolledCtrlEquiv layout_step layout_s ((eIOf I_6).symm (s₂, false)) =
          (c2, r2, finProdFinEquiv (ws2, finProdFinEquiv (wh2, finTwoEquiv.symm false))) := by
        simp [e_blk] at hs2; simp [c5UncontrolledCtrlEquiv, hl2, hs2]
      rw [he1, he2]
      simp only [controlled, Matrix.of_apply, kronecker_apply', Matrix.one_apply,
        finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, (finTwoEquiv.symm).injective.eq_iff]
      cases a₁
      · simp only [↓reduceIte, and_true, e_blk, Equiv.prodCongr_apply]
        change (if c1 = c2 then _ else 0) =
          (if (layout_s (e_blk b1)).1 = (layout_s (e_blk b2)).1 then
            if (layout_s (e_blk b1)).1 then
              (if adj_s then star (O k) else O k) (layout_s (e_blk b1)).2.1 (layout_s (e_blk b2)).2.1 *
                (if (layout_s (e_blk b1)).2.2 = (layout_s (e_blk b2)).2.2 then 1 else 0)
            else if (layout_s (e_blk b1)).2 = (layout_s (e_blk b2)).2 then 1 else 0
          else 0) * (if wh1 = wh2 then 1 else 0)
        rw [hs1, hs2]
        by_cases hc : c1 = c2
        · subst hc
          cases c1 <;>
            by_cases hr : r1 = r2 <;> by_cases hws : ws1 = ws2 <;> by_cases hwh : wh1 = wh2 <;>
            simp [hr, hws, hwh]
        · simp [hc]
      · cases c1 <;> cases c2 <;> simp

private def c5ControlledQEquiv {N b w a_5 I_6 w_step w_s : ℕ} {k : Fin 5}
    (layout_step : Fin I_6 ≃ Bool × ((Qubits a_5 × Fin (N * N + N)) × Fin w_step))
    (layout_s : Qubits a_5 × (Fin N × Fin N ⊕ Fin N) ≃ OptimalQLSP.OracleRegisters N b w k × Fin w_s) :
    Fin (I_6 * 2) ≃ Bool × (OptimalQLSP.OracleRegisters N b w k × Fin (w_s * (w_step * 2))) :=
  let e_blk := Equiv.prodCongr (Equiv.refl (Qubits a_5)) (e_sys N)
  (eIOf I_6).trans
    ((Equiv.prodCongr
      (layout_step.trans (Equiv.prodCongr (Equiv.refl Bool)
        (Equiv.prodCongr (e_blk.trans layout_s) (Equiv.refl (Fin w_step)))))
      (Equiv.refl Bool)).trans
      ⟨fun ⟨⟨c, ⟨⟨reg, ws⟩, wh⟩⟩, anc⟩ =>
        (c, reg, finProdFinEquiv (ws, finProdFinEquiv (wh, finTwoEquiv.symm anc))),
       fun ⟨c, reg, f3⟩ =>
         let p := finProdFinEquiv.symm f3
         let q := finProdFinEquiv.symm p.2
         ((c, ((reg, p.1), q.1)), finTwoEquiv q.2),
       fun ⟨⟨c, ⟨⟨reg, ws⟩, wh⟩⟩, anc⟩ => by
         dsimp only
         simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply],
       fun ⟨c, reg, f3⟩ => by
         dsimp only
         simp only [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply]⟩)

private def c5ControlledCCEquiv {N b w a_5 I_6 w_step w_s : ℕ} {k : Fin 5}
    (layout_step : Fin I_6 ≃ Bool × ((Qubits a_5 × Fin (N * N + N)) × Fin w_step))
    (layout_s : Qubits a_5 × (Fin N × Fin N ⊕ Fin N) ≃
      Bool × (OptimalQLSP.OracleRegisters N b w k × Fin w_s)) :
    Fin I_6 ≃ (Bool × Bool) × (OptimalQLSP.OracleRegisters N b w k × Fin (w_s * w_step)) :=
  let e_blk := Equiv.prodCongr (Equiv.refl (Qubits a_5)) (e_sys N)
  layout_step.trans
    ((Equiv.prodCongr (Equiv.refl Bool)
      (Equiv.prodCongr (e_blk.trans layout_s) (Equiv.refl (Fin w_step)))).trans
      ⟨fun ⟨c_out, ⟨⟨c_in, ⟨reg, ws⟩⟩, wh⟩⟩ => ((c_out, c_in), (reg, finProdFinEquiv (ws, wh))),
       fun ⟨⟨c_out, c_in⟩, ⟨reg, f2⟩⟩ =>
         let p := finProdFinEquiv.symm f2
         (c_out, ((c_in, (reg, p.1)), p.2)),
       fun ⟨c_out, ⟨⟨c_in, ⟨reg, ws⟩⟩, wh⟩⟩ => by
         dsimp only
         simp only [Equiv.symm_apply_apply],
       fun ⟨⟨c_out, c_in⟩, ⟨reg, f2⟩⟩ => by
         dsimp only
         simp only [Prod.mk.eta, Equiv.apply_symm_apply]⟩)

private def compileC5StepControlled {N b w a_5 I_6 w_step : ℕ}
    (layout_step : Fin I_6 ≃ Bool × ((Qubits a_5 × Fin (N * N + N)) × Fin w_step)) :
    FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)) →
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_6 * 2))
  | .known U =>
      let e_blk := Equiv.prodCongr (Equiv.refl (Qubits a_5)) (e_sys N)
      [.known ⟨liftKnownU _, liftKnownU_mem_unitary (known_ctl_lift_mem_unitary e_blk layout_step U)⟩]
  | .query k adj_s w_s layout_s =>
      [.controlledQuery k rfl adj_s (w_s * (w_step * 2)) (c5ControlledQEquiv layout_step layout_s)]
  | .controlledQuery k _ adj_s _w_s layout_s =>
      cqueryOnCond k adj_s (c5ControlledCCEquiv layout_step layout_s) boolPairEquiv
        (fun p => p.1 && p.2)

private lemma compileC5StepControlled_weight {N b w a_5 I_6 w_step : ℕ}
    (layout_step : Fin I_6 ≃ Bool × ((Qubits a_5 × Fin (N * N + N)) × Fin w_step))
    (s : FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)))
    (weight : Fin 5 → ℕ) :
    ((compileC5StepControlled layout_step s).map (stepWeight weight)).sum = stepWeight weight s := by
  cases s <;> simp [compileC5StepControlled, cqueryOnCond, stepWeight]

private lemma compileC5StepControlled_preserves {N b w a_5 I_6 w_step : ℕ}
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (layout_step : Fin I_6 ≃ Bool × ((Qubits a_5 × Fin (N * N + N)) × Fin w_step))
    (s : FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N))) :
    let e_blk := Equiv.prodCongr (Equiv.refl (Qubits a_5)) (e_sys N)
    PreservesFalseSlice
      (FiniteOracleCircuit.unitary (compileC5StepControlled layout_step s) O)
      ((controlled (Matrix.kronecker ((s.mat O).submatrix e_blk e_blk)
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step) := by
  intro e_blk
  cases s with
  | known U =>
      simpa only [compileC5StepControlled, FiniteOracleCircuit.unitary, FiniteOracleStep.mat,
        List.reverse_singleton, List.map_singleton, List.prod_singleton] using
        liftKnownU_preserves ((controlled (Matrix.kronecker ((U : Matrix _ _ ℂ).submatrix e_blk e_blk)
          (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step)
  | query k adj_s w_s layout_s =>
      intro s₁ a₁ s₂
      simp only [compileC5StepControlled, FiniteOracleCircuit.unitary, List.reverse_singleton,
        List.map_singleton, List.prod_singleton, FiniteOracleStep.mat, Matrix.submatrix_apply]
      rcases hl1 : layout_step s₁ with ⟨c1, b1, wh1⟩
      rcases hl2 : layout_step s₂ with ⟨c2, b2, wh2⟩
      rcases hs1 : layout_s (e_blk b1) with ⟨r1, ws1⟩
      rcases hs2 : layout_s (e_blk b2) with ⟨r2, ws2⟩
      have he1 : c5ControlledQEquiv layout_step layout_s ((eIOf I_6).symm (s₁, a₁)) =
          (c1, r1, finProdFinEquiv (ws1, finProdFinEquiv (wh1, finTwoEquiv.symm a₁))) := by
        simp [e_blk] at hs1; simp [c5ControlledQEquiv, hl1, hs1]
      have he2 : c5ControlledQEquiv layout_step layout_s ((eIOf I_6).symm (s₂, false)) =
          (c2, r2, finProdFinEquiv (ws2, finProdFinEquiv (wh2, finTwoEquiv.symm false))) := by
        simp [e_blk] at hs2; simp [c5ControlledQEquiv, hl2, hs2]
      rw [he1, he2]
      simp only [controlled, Matrix.of_apply, kronecker_apply', Matrix.one_apply,
        finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, (finTwoEquiv.symm).injective.eq_iff]
      cases a₁
      · simp only [↓reduceIte, and_true, e_blk, Equiv.prodCongr_apply]
        by_cases hc : c1 = c2
        · subst hc
          cases c1
          · have hbe : b1 = b2 ↔ r1 = r2 ∧ ws1 = ws2 := by
              rw [← e_blk.injective.eq_iff, ← layout_s.injective.eq_iff, hs1, hs2, Prod.mk.injEq]
            by_cases hr : r1 = r2 <;> by_cases hws : ws1 = ws2 <;> by_cases hwh : wh1 = wh2 <;>
              simp [hbe, hr, hws, hwh]
          · change (if adj_s then star (O k) else O k) r1 r2 *
                (if ws1 = ws2 ∧ wh1 = wh2 then 1 else 0) =
              (if adj_s then star (O k) else O k) (layout_s (e_blk b1)).1 (layout_s (e_blk b2)).1 *
                (if (layout_s (e_blk b1)).2 = (layout_s (e_blk b2)).2 then 1 else 0) *
                (if wh1 = wh2 then 1 else 0)
            rw [hs1, hs2]
            by_cases hws : ws1 = ws2 <;> by_cases hwh : wh1 = wh2 <;> simp [hws, hwh]
        · simp [hc]
      · cases c1 <;> cases c2 <;> simp
  | controlledQuery k hk adj_s w_s layout_s =>
      have hbase := cqueryOnCond_preserves O k adj_s (c5ControlledCCEquiv layout_step layout_s)
        boolPairEquiv (fun p => p.1 && p.2)
      refine Eq.subst (motive := fun M => PreservesFalseSlice _ M) ?_ hbase
      ext s₁ s₂
      simp only [Matrix.submatrix_apply, condOp, controlled, Matrix.of_apply,
        kronecker_apply', Matrix.one_apply, FiniteOracleStep.mat]
      rcases hl1 : layout_step s₁ with ⟨co1, b1, wh1⟩
      rcases hl2 : layout_step s₂ with ⟨co2, b2, wh2⟩
      rcases hs1 : layout_s (e_blk b1) with ⟨ci1, r1, ws1⟩
      rcases hs2 : layout_s (e_blk b2) with ⟨ci2, r2, ws2⟩
      have he1 : c5ControlledCCEquiv layout_step layout_s s₁ =
          ((co1, ci1), (r1, finProdFinEquiv (ws1, wh1))) := by
        simp [e_blk] at hs1; simp [c5ControlledCCEquiv, hl1, hs1]
      have he2 : c5ControlledCCEquiv layout_step layout_s s₂ =
          ((co2, ci2), (r2, finProdFinEquiv (ws2, wh2))) := by
        simp [e_blk] at hs2; simp [c5ControlledCCEquiv, hl2, hs2]
      rw [he1, he2]
      simp only [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
      have hbe : e_blk b1 = e_blk b2 ↔ ci1 = ci2 ∧ r1 = r2 ∧ ws1 = ws2 := by
        rw [← layout_s.injective.eq_iff, hs1, hs2, Prod.mk.injEq, Prod.mk.injEq]
      have hbe' : b1 = b2 ↔ ci1 = ci2 ∧ r1 = r2 ∧ ws1 = ws2 := by
        rw [← e_blk.injective.eq_iff]
        exact hbe
      by_cases hco : co1 = co2 <;> by_cases hci : ci1 = ci2
      · subst hco; subst hci
        cases co1 <;> cases ci1 <;>
          by_cases hr : r1 = r2 <;> by_cases hws : ws1 = ws2 <;> by_cases hwh : wh1 = wh2 <;>
          simp [hbe', hr, hws, hwh]
      · simp [hbe', hco, hci]
      · simp [hco, hci]
      · simp [hco, hci]

private def q4Equiv {N b w I_6 w_step : ℕ} (hN : 0 < N)
    (layout_step : Fin I_6 ≃ Qubits (Nat.clog 2 (N * N + N) + w) × Fin w_step) :
    Fin (I_6 * 2) ≃ OptimalQLSP.OracleRegisters N b w 4 ×
      Fin (2 ^ (Nat.clog 2 (N * N + N) - Nat.clog 2 N) * (w_step * 2)) :=
  (eIOf I_6).trans
    ((Equiv.prodCongr (layout_step.trans (Equiv.prodCongr (ePrepEquiv N w hN) (Equiv.refl (Fin w_step))))
      (Equiv.refl Bool)).trans
      ⟨fun ⟨⟨⟨q_pad, q_4⟩, wh⟩, anc⟩ =>
        (q_4, finProdFinEquiv (bitsEquivFin _ q_pad, finProdFinEquiv (wh, finTwoEquiv.symm anc))),
       fun ⟨q_4, f3⟩ =>
         let p := finProdFinEquiv.symm f3
         let q := finProdFinEquiv.symm p.2
         ((((bitsEquivFin _).symm p.1, q_4), q.1), finTwoEquiv q.2),
       fun ⟨⟨⟨q_pad, q_4⟩, wh⟩, anc⟩ => by
         dsimp only
         simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply],
       fun ⟨q_4, f3⟩ => by
         dsimp only
         simp only [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply]⟩)

private def cq4Equiv {N b w I_6 w_step : ℕ} (hN : 0 < N)
    (layout_step : Fin I_6 ≃ Bool × (Qubits (Nat.clog 2 (N * N + N) + w) × Fin w_step)) :
    Fin (I_6 * 2) ≃ Bool × (OptimalQLSP.OracleRegisters N b w 4 ×
      Fin (2 ^ (Nat.clog 2 (N * N + N) - Nat.clog 2 N) * (w_step * 2))) :=
  (eIOf I_6).trans
    ((Equiv.prodCongr
      (layout_step.trans (Equiv.prodCongr (Equiv.refl Bool)
        (Equiv.prodCongr (ePrepEquiv N w hN) (Equiv.refl (Fin w_step)))))
      (Equiv.refl Bool)).trans
      ⟨fun ⟨⟨c, ⟨⟨q_pad, q_4⟩, wh⟩⟩, anc⟩ =>
        (c, q_4, finProdFinEquiv (bitsEquivFin _ q_pad, finProdFinEquiv (wh, finTwoEquiv.symm anc))),
       fun ⟨c, q_4, f3⟩ =>
         let p := finProdFinEquiv.symm f3
         let q := finProdFinEquiv.symm p.2
         ((c, (((bitsEquivFin _).symm p.1, q_4), q.1)), finTwoEquiv q.2),
       fun ⟨⟨c, ⟨⟨q_pad, q_4⟩, wh⟩⟩, anc⟩ => by
         dsimp only
         simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply],
       fun ⟨c, q_4, f3⟩ => by
         dsimp only
         simp only [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply]⟩)

private def compileQuery {N b w a_5 I_6 : ℕ} (hN : 0 < N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)))
    (k : Fin 2) (adj : Bool) (w_step : ℕ)
    (layout_step : Fin I_6 ≃ BlockQLSPRegs a_5 (N * N + N) w k × Fin w_step) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_6 * 2)) :=
  match k, layout_step with
  | ⟨0, _⟩, layout_step =>
      let c_tgt := if adj then circuitAdj c_5 else c_5
      c_tgt.flatMap (compileC5StepUncontrolled layout_step)
  | ⟨1, _⟩, layout_step =>
      let step2_U : Matrix (Fin I_6) (Fin I_6) ℂ :=
        (Matrix.kronecker (simBM_step2 N hN w) (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix
          layout_step layout_step
      let hstep2_U : step2_U ∈ Matrix.unitaryGroup (Fin I_6) ℂ :=
        submatrix_mem_unitary layout_step
          (kronecker_mem_unitary (simBM_step2_mem_unitary N hN w)
            (one_mem (Matrix.unitaryGroup (Fin w_step) ℂ)))
      let U_known : Matrix.unitaryGroup (Fin (I_6 * 2)) ℂ :=
        ⟨liftKnownU step2_U, liftKnownU_mem_unitary hstep2_U⟩
      let q4_step := FiniteOracleStep.query (4 : Fin 5) adj
        (2 ^ (Nat.clog 2 (N * N + N) - Nat.clog 2 N) * (w_step * 2)) (q4Equiv hN layout_step)
      if adj then [.known (star U_known), q4_step] else [q4_step, .known U_known]
  | ⟨k + 2, hk⟩, _ => False.elim (by omega)

private def compileControlledQuery {N b w a_5 I_6 : ℕ} (hN : 0 < N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)))
    (k : Fin 2) (adj : Bool) (w_step : ℕ)
    (layout_step : Fin I_6 ≃ Bool × (BlockQLSPRegs a_5 (N * N + N) w k × Fin w_step)) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_6 * 2)) :=
  match k, layout_step with
  | ⟨0, _⟩, layout_step =>
      let c_tgt := if adj then circuitAdj c_5 else c_5
      c_tgt.flatMap (compileC5StepControlled layout_step)
  | ⟨1, _⟩, layout_step =>
      let step2_U : Matrix (Fin I_6) (Fin I_6) ℂ :=
        (controlled (Matrix.kronecker (simBM_step2 N hN w)
          (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step
      let hstep2_U : step2_U ∈ Matrix.unitaryGroup (Fin I_6) ℂ :=
        submatrix_mem_unitary layout_step
          (controlled_mem_unitary
            (kronecker_mem_unitary (simBM_step2_mem_unitary N hN w)
              (one_mem (Matrix.unitaryGroup (Fin w_step) ℂ))))
      let U_known : Matrix.unitaryGroup (Fin (I_6 * 2)) ℂ :=
        ⟨liftKnownU step2_U, liftKnownU_mem_unitary hstep2_U⟩
      let q4_step := FiniteOracleStep.controlledQuery (4 : Fin 5) rfl adj
        (2 ^ (Nat.clog 2 (N * N + N) - Nat.clog 2 N) * (w_step * 2)) (cq4Equiv hN layout_step)
      if adj then [.known (star U_known), q4_step] else [q4_step, .known U_known]
  | ⟨k + 2, hk⟩, _ => False.elim (by omega)

private def compileStep {N b w a_5 I_6 : ℕ} (hN : 0 < N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N))) :
    FiniteOracleStep (BlockQLSPRegs a_5 (N * N + N) w) (fun _ => true) (Fin I_6) →
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_6 * 2))
  | .known U => [.known ⟨liftKnownU U, liftKnownU_mem_unitary U.prop⟩]
  | .query k adj w_step layout_step => compileQuery hN c_5 k adj w_step layout_step
  | .controlledQuery k _ adj w_step layout_step =>
      compileControlledQuery hN c_5 k adj w_step layout_step

private lemma list_sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma compileStep_weight_le {N b w a_5 I_6 C_5 : ℕ} (hN : 0 < N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)))
    (hc5 : matrixQueries c_5 ≤ C_5)
    (step : FiniteOracleStep (BlockQLSPRegs a_5 (N * N + N) w) (fun _ => true) (Fin I_6)) :
    ((compileStep hN c_5 step).map (stepWeight (fun k : Fin 5 => if k = 4 then 0 else 1))).sum ≤
      C_5 * stepWeight (fun _ => 1) step := by
  let wt : Fin 5 → ℕ := fun k => if k = 4 then 0 else 1
  have hwt_tgt : ∀ adj : Bool,
      ((if adj then circuitAdj c_5 else c_5).map (stepWeight wt)).sum = matrixQueries c_5 := by
    intro adj
    cases adj
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact circuit_weight_eq_matrixQueries c_5
    · simp only [↓reduceIte]
      rw [circuit_weight_eq_matrixQueries (circuitAdj c_5)]
      unfold matrixQueries
      rw [circuitAdj_queryCount c_5 0, circuitAdj_queryCount c_5 1,
        circuitAdj_queryCount c_5 2, circuitAdj_queryCount c_5 3]
  cases step with
  | known U => simp [compileStep, stepWeight]
  | query k adj w_step layout_step =>
      fin_cases k
      · dsimp [compileStep, compileQuery, stepWeight]
        rw [list_sum_map_flatMap]
        have hcongr : (if adj then circuitAdj c_5 else c_5).map
            (fun a => ((compileC5StepUncontrolled layout_step a).map (stepWeight wt)).sum) =
            (if adj then circuitAdj c_5 else c_5).map (stepWeight wt) :=
          List.map_congr_left fun a _ => compileC5StepUncontrolled_weight layout_step a wt
        rw [hcongr, hwt_tgt adj, mul_one]
        exact hc5
      · dsimp [compileStep, compileQuery, stepWeight]
        cases adj <;> simp [stepWeight]
  | controlledQuery k hk adj w_step layout_step =>
      fin_cases k
      · dsimp [compileStep, compileControlledQuery, stepWeight]
        rw [list_sum_map_flatMap]
        have hcongr : (if adj then circuitAdj c_5 else c_5).map
            (fun a => ((compileC5StepControlled layout_step a).map (stepWeight wt)).sum) =
            (if adj then circuitAdj c_5 else c_5).map (stepWeight wt) :=
          List.map_congr_left fun a _ => compileC5StepControlled_weight layout_step a wt
        rw [hcongr, hwt_tgt adj, mul_one]
        exact hc5
      · dsimp [compileStep, compileControlledQuery, stepWeight]
        cases adj <;> simp [stepWeight]

private lemma compileQuery1_preserves {N b w I_6 w_step : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (adj : Bool)
    (layout_step : Fin I_6 ≃ Qubits (Nat.clog 2 (N * N + N) + w) × Fin w_step) :
    let step2_U : Matrix (Fin I_6) (Fin I_6) ℂ :=
      (Matrix.kronecker (simBM_step2 N hN w) (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix
        layout_step layout_step
    let hstep2_U : step2_U ∈ Matrix.unitaryGroup (Fin I_6) ℂ :=
      submatrix_mem_unitary layout_step
        (kronecker_mem_unitary (simBM_step2_mem_unitary N hN w)
          (one_mem (Matrix.unitaryGroup (Fin w_step) ℂ)))
    let U_known : Matrix.unitaryGroup (Fin (I_6 * 2)) ℂ :=
      ⟨liftKnownU step2_U, liftKnownU_mem_unitary hstep2_U⟩
    let q4_step : FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_6 * 2)) :=
      FiniteOracleStep.query (4 : Fin 5) adj
        (2 ^ (Nat.clog 2 (N * N + N) - Nat.clog 2 N) * (w_step * 2)) (q4Equiv (b := b) hN layout_step)
    PreservesFalseSlice
      (FiniteOracleCircuit.unitary
        (if adj then [.known (star U_known), q4_step] else [q4_step, .known U_known]) O)
      ((Matrix.kronecker
        (if adj then star (simBM_step2 N hN w * simBM_step1 N hN w (O 4))
         else simBM_step2 N hN w * simBM_step1 N hN w (O 4))
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step) := by
  intro step2_U hstep2_U U_known q4_step
  let O4 : Matrix (Qubits (Nat.clog 2 N + w)) (Qubits (Nat.clog 2 N + w)) ℂ := O 4
  have hq4 : PreservesFalseSlice (q4_step.mat O)
      ((Matrix.kronecker (if adj then star (simBM_step1 N hN w O4) else simBM_step1 N hN w O4)
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step) := by
    intro s₁ a₁ s₂
    simp only [q4_step, FiniteOracleStep.mat, Matrix.submatrix_apply]
    rcases hl1 : layout_step s₁ with ⟨qm1, wh1⟩
    rcases hl2 : layout_step s₂ with ⟨qm2, wh2⟩
    rcases hp1 : ePrepEquiv N w hN qm1 with ⟨pad1, q1⟩
    rcases hp2 : ePrepEquiv N w hN qm2 with ⟨pad2, q2⟩
    have he1 : q4Equiv (b := b) hN layout_step ((eIOf I_6).symm (s₁, a₁)) =
        (q1, finProdFinEquiv (bitsEquivFin _ pad1, finProdFinEquiv (wh1, finTwoEquiv.symm a₁))) := by
      dsimp [q4Equiv]; rw [(eIOf I_6).apply_symm_apply]; simp [hl1, hp1]; rfl
    have he2 : q4Equiv (b := b) hN layout_step ((eIOf I_6).symm (s₂, false)) =
        (q2, finProdFinEquiv (bitsEquivFin _ pad2, finProdFinEquiv (wh2, finTwoEquiv.symm false))) := by
      dsimp [q4Equiv]; rw [(eIOf I_6).apply_symm_apply]; simp [hl2, hp2]; rfl
    rw [he1, he2]
    change Matrix.kronecker (if adj then star O4 else O4)
        (1 : Matrix (Fin (2 ^ (Nat.clog 2 (N * N + N) - Nat.clog 2 N) * (w_step * 2)))
          (Fin (2 ^ (Nat.clog 2 (N * N + N) - Nat.clog 2 N) * (w_step * 2))) ℂ)
        (q1, finProdFinEquiv (bitsEquivFin _ pad1, finProdFinEquiv (wh1, finTwoEquiv.symm a₁)))
        (q2, finProdFinEquiv (bitsEquivFin _ pad2, finProdFinEquiv (wh2, finTwoEquiv.symm false))) = _
    dsimp only [simBM_step1] at *
    simp only [kronecker_apply', Matrix.one_apply,
      finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
      (bitsEquivFin _).injective.eq_iff, (finTwoEquiv.symm).injective.eq_iff]
    cases a₁
    · cases adj
      · simp only [↓reduceIte]
        by_cases hpad : pad1 = pad2 <;> by_cases hwh : wh1 = wh2 <;> simp [hp1, hp2, hpad, hwh]
      · simp only [↓reduceIte]
        by_cases hpad : pad1 = pad2
        · subst hpad; by_cases hwh : wh1 = wh2 <;> simp [hp1, hp2, hwh]
        · have hne : pad2 ≠ pad1 := Ne.symm hpad
          simp [hp1, hp2, hpad, hne]
    · simp
  cases adj
  · rw [if_neg Bool.false_ne_true]
    have hcirc : FiniteOracleCircuit.unitary [q4_step, .known U_known] O =
        (U_known : Matrix _ _ ℂ) * q4_step.mat O := by
      simp [FiniteOracleCircuit.unitary, FiniteOracleStep.mat]
    rw [hcirc]
    have hmul :
        (Matrix.kronecker (simBM_step2 N hN w * simBM_step1 N hN w O4)
          (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step =
        step2_U *
        (Matrix.kronecker (simBM_step1 N hN w O4)
          (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step := by
      dsimp only [step2_U]
      rw [Matrix.submatrix_mul_equiv _ _ layout_step layout_step layout_step, kronecker_mul_one]
    change PreservesFalseSlice _
      ((Matrix.kronecker (simBM_step2 N hN w * simBM_step1 N hN w O4)
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step)
    rw [hmul]
    exact preservesFalseSlice_mul (liftKnownU_preserves step2_U) (by simpa using hq4)
  · rw [if_pos rfl]
    have hcirc : FiniteOracleCircuit.unitary [.known (star U_known), q4_step] O =
        q4_step.mat O * ((star U_known : Matrix.unitaryGroup (Fin (I_6 * 2)) ℂ) : Matrix _ _ ℂ) := by
      simp [FiniteOracleCircuit.unitary, FiniteOracleStep.mat]
    rw [hcirc]
    have hstar : ((star U_known : Matrix.unitaryGroup (Fin (I_6 * 2)) ℂ) : Matrix _ _ ℂ) =
        liftKnownU (star step2_U) := by
      change star (liftKnownU step2_U) = liftKnownU (star step2_U)
      ext x y
      by_cases h : (eIOf I_6 x).2 = (eIOf I_6 y).2
      · simp [liftKnownU, Matrix.star_apply, Matrix.one_apply, h]
      · simp [liftKnownU, Matrix.star_apply, h, Ne.symm h]
    have hmul :
        (Matrix.kronecker (star (simBM_step2 N hN w * simBM_step1 N hN w O4))
          (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step =
        (Matrix.kronecker (star (simBM_step1 N hN w O4))
          (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step *
        star step2_U := by
      dsimp only [step2_U]
      rw [StarMul.star_mul, kronecker_mul_one,
        ← Matrix.submatrix_mul_equiv _ _ layout_step layout_step layout_step]
      congr 1
      ext x y
      by_cases hw : (layout_step x).2 = (layout_step y).2 <;>
        simp [Matrix.star_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          hw, eq_comm]
    change PreservesFalseSlice _
      ((Matrix.kronecker (star (simBM_step2 N hN w * simBM_step1 N hN w O4))
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step)
    rw [hstar, hmul]
    exact preservesFalseSlice_mul (by simpa using hq4) (liftKnownU_preserves (star step2_U))

private lemma compileControlledQuery1_preserves {N b w I_6 w_step : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (adj : Bool)
    (layout_step : Fin I_6 ≃ Bool × (Qubits (Nat.clog 2 (N * N + N) + w) × Fin w_step)) :
    let step2_U : Matrix (Fin I_6) (Fin I_6) ℂ :=
      (controlled (Matrix.kronecker (simBM_step2 N hN w)
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step
    let hstep2_U : step2_U ∈ Matrix.unitaryGroup (Fin I_6) ℂ :=
      submatrix_mem_unitary layout_step
        (controlled_mem_unitary
          (kronecker_mem_unitary (simBM_step2_mem_unitary N hN w)
            (one_mem (Matrix.unitaryGroup (Fin w_step) ℂ))))
    let U_known : Matrix.unitaryGroup (Fin (I_6 * 2)) ℂ :=
      ⟨liftKnownU step2_U, liftKnownU_mem_unitary hstep2_U⟩
    let q4_step : FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_6 * 2)) :=
      FiniteOracleStep.controlledQuery (4 : Fin 5) rfl adj
        (2 ^ (Nat.clog 2 (N * N + N) - Nat.clog 2 N) * (w_step * 2)) (cq4Equiv (b := b) hN layout_step)
    PreservesFalseSlice
      (FiniteOracleCircuit.unitary
        (if adj then [.known (star U_known), q4_step] else [q4_step, .known U_known]) O)
      ((controlled (Matrix.kronecker
        (if adj then star (simBM_step2 N hN w * simBM_step1 N hN w (O 4))
         else simBM_step2 N hN w * simBM_step1 N hN w (O 4))
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step) := by
  intro step2_U hstep2_U U_known q4_step
  let O4 : Matrix (Qubits (Nat.clog 2 N + w)) (Qubits (Nat.clog 2 N + w)) ℂ := O 4
  have hq4 : PreservesFalseSlice (q4_step.mat O)
      ((controlled (Matrix.kronecker
        (if adj then star (simBM_step1 N hN w O4) else simBM_step1 N hN w O4)
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step) := by
    intro s₁ a₁ s₂
    simp only [q4_step, FiniteOracleStep.mat, Matrix.submatrix_apply]
    rcases hl1 : layout_step s₁ with ⟨c1, qm1, wh1⟩
    rcases hl2 : layout_step s₂ with ⟨c2, qm2, wh2⟩
    rcases hp1 : ePrepEquiv N w hN qm1 with ⟨pad1, q1⟩
    rcases hp2 : ePrepEquiv N w hN qm2 with ⟨pad2, q2⟩
    have he1 : cq4Equiv (b := b) hN layout_step ((eIOf I_6).symm (s₁, a₁)) =
        (c1, q1, finProdFinEquiv (bitsEquivFin _ pad1, finProdFinEquiv (wh1, finTwoEquiv.symm a₁))) := by
      dsimp [cq4Equiv]; rw [(eIOf I_6).apply_symm_apply]; simp [hl1, hp1]; rfl
    have he2 : cq4Equiv (b := b) hN layout_step ((eIOf I_6).symm (s₂, false)) =
        (c2, q2, finProdFinEquiv (bitsEquivFin _ pad2, finProdFinEquiv (wh2, finTwoEquiv.symm false))) := by
      dsimp [cq4Equiv]; rw [(eIOf I_6).apply_symm_apply]; simp [hl2, hp2]; rfl
    rw [he1, he2]
    change controlled (Matrix.kronecker (if adj then star O4 else O4)
        (1 : Matrix (Fin (2 ^ (Nat.clog 2 (N * N + N) - Nat.clog 2 N) * (w_step * 2)))
          (Fin (2 ^ (Nat.clog 2 (N * N + N) - Nat.clog 2 N) * (w_step * 2))) ℂ))
        (c1, q1, finProdFinEquiv (bitsEquivFin _ pad1, finProdFinEquiv (wh1, finTwoEquiv.symm a₁)))
        (c2, q2, finProdFinEquiv (bitsEquivFin _ pad2, finProdFinEquiv (wh2, finTwoEquiv.symm false))) = _
    dsimp only [simBM_step1] at *
    simp only [controlled, Matrix.of_apply, kronecker_apply', Matrix.one_apply,
      finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, (bitsEquivFin _).injective.eq_iff,
      (finTwoEquiv.symm).injective.eq_iff]
    have hqm : qm1 = qm2 ↔ pad1 = pad2 ∧ q1 = q2 := by
      rw [← (ePrepEquiv N w hN).injective.eq_iff, hp1, hp2, Prod.mk.injEq]
    cases a₁
    · simp only [↓reduceIte, and_true]
      by_cases hc : c1 = c2
      · subst hc
        cases c1
        · by_cases hpad : pad1 = pad2 <;> by_cases hq : q1 = q2 <;> by_cases hwh : wh1 = wh2 <;>
            simp [hqm, hpad, hq, hwh]
        · cases adj
          · simp only [↓reduceIte]
            by_cases hpad : pad1 = pad2 <;> by_cases hwh : wh1 = wh2 <;> simp [hp1, hp2, hpad, hwh]
          · simp only [↓reduceIte]
            by_cases hpad : pad1 = pad2
            · subst hpad; by_cases hwh : wh1 = wh2 <;> simp [hp1, hp2, hwh]
            · have hne : pad2 ≠ pad1 := Ne.symm hpad
              simp [hp1, hp2, hpad, hne]
      · simp [hc]
    · cases c1 <;> cases c2 <;> simp
  cases adj
  · rw [if_neg Bool.false_ne_true]
    have hcirc : FiniteOracleCircuit.unitary [q4_step, .known U_known] O =
        (U_known : Matrix _ _ ℂ) * q4_step.mat O := by
      simp [FiniteOracleCircuit.unitary, FiniteOracleStep.mat]
    rw [hcirc]
    have hmul :
        (controlled (Matrix.kronecker (simBM_step2 N hN w * simBM_step1 N hN w O4)
          (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step =
        step2_U *
        (controlled (Matrix.kronecker (simBM_step1 N hN w O4)
          (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step := by
      dsimp only [step2_U]
      rw [Matrix.submatrix_mul_equiv _ _ layout_step layout_step layout_step,
        ← controlled_mul_matrix, kronecker_mul_one]
    change PreservesFalseSlice _
      ((controlled (Matrix.kronecker (simBM_step2 N hN w * simBM_step1 N hN w O4)
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step)
    rw [hmul]
    exact preservesFalseSlice_mul (liftKnownU_preserves step2_U) (by simpa using hq4)
  · rw [if_pos rfl]
    have hcirc : FiniteOracleCircuit.unitary [.known (star U_known), q4_step] O =
        q4_step.mat O * ((star U_known : Matrix.unitaryGroup (Fin (I_6 * 2)) ℂ) : Matrix _ _ ℂ) := by
      simp [FiniteOracleCircuit.unitary, FiniteOracleStep.mat]
    rw [hcirc]
    have hstar : ((star U_known : Matrix.unitaryGroup (Fin (I_6 * 2)) ℂ) : Matrix _ _ ℂ) =
        liftKnownU (star step2_U) := by
      change star (liftKnownU step2_U) = liftKnownU (star step2_U)
      ext x y
      by_cases h : (eIOf I_6 x).2 = (eIOf I_6 y).2
      · simp [liftKnownU, Matrix.star_apply, Matrix.one_apply, h]
      · simp [liftKnownU, Matrix.star_apply, h, Ne.symm h]
    have hmul :
        (controlled (Matrix.kronecker (star (simBM_step2 N hN w * simBM_step1 N hN w O4))
          (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step =
        (controlled (Matrix.kronecker (star (simBM_step1 N hN w O4))
          (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step *
        star step2_U := by
      dsimp only [step2_U]
      rw [StarMul.star_mul, kronecker_mul_one, controlled_mul_matrix,
        ← Matrix.submatrix_mul_equiv _ _ layout_step layout_step layout_step]
      congr 1
      ext x y
      cases h1 : (layout_step x).1 <;> cases h2 : (layout_step y).1
      · simp only [Matrix.submatrix_apply, controlled, Matrix.of_apply, h1, h2, ↓reduceIte,
          Matrix.star_apply, Matrix.one_apply, Prod.ext_iff]
        by_cases hq : (layout_step x).2.1 = (layout_step y).2.1 <;>
          by_cases hw : (layout_step x).2.2 = (layout_step y).2.2 <;>
          simp [hq, hw, Ne.symm]
      · simp [Matrix.star_apply, Matrix.submatrix_apply, controlled, h1, h2]
      · simp [Matrix.star_apply, Matrix.submatrix_apply, controlled, h1, h2]
      · simp only [Matrix.submatrix_apply, controlled, Matrix.of_apply, h1, h2, ↓reduceIte,
          Matrix.star_apply, kronecker_apply', Matrix.one_apply]
        by_cases hw : (layout_step x).2.2 = (layout_step y).2.2 <;> simp [hw, Ne.symm]
    change PreservesFalseSlice _
      ((controlled (Matrix.kronecker (star (simBM_step2 N hN w * simBM_step1 N hN w O4))
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step)
    rw [hstar, hmul]
    exact preservesFalseSlice_mul (by simpa using hq4) (liftKnownU_preserves (star step2_U))

private lemma compileStep_preserves {N b w a_5 I_6 : ℕ} (hN : 0 < N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)))
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (step : FiniteOracleStep (BlockQLSPRegs a_5 (N * N + N) w) (fun _ => true) (Fin I_6)) :
    PreservesFalseSlice (FiniteOracleCircuit.unitary (compileStep hN c_5 step) O)
      (step.mat (simO hN (c_5.unitary O) (O 4))) := by
  cases step with
  | known U =>
      simpa [compileStep, FiniteOracleCircuit.unitary, FiniteOracleStep.mat] using
        liftKnownU_preserves (U : Matrix (Fin I_6) (Fin I_6) ℂ)
  | query k adj w_step layout_step =>
      fin_cases k
      · dsimp only [Fin.zero_eta, Fin.isValue] at layout_step ⊢
        let layout' : Fin I_6 ≃ (Qubits a_5 × Fin (N * N + N)) × Fin w_step := layout_step
        dsimp only [compileStep, compileQuery, FiniteOracleStep.mat, simO]
        let e_blk := Equiv.prodCongr (Equiv.refl (Qubits a_5)) (e_sys N)
        let G : Matrix (Qubits a_5 × (Fin N × Fin N ⊕ Fin N))
            (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)) ℂ → Matrix (Fin I_6) (Fin I_6) ℂ :=
          fun M => (Matrix.kronecker (M.submatrix e_blk e_blk)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout' layout'
        have hG1 : G 1 = 1 := by
          ext x y
          have hxy : x = y ↔ (layout' x).1 = (layout' y).1 ∧ (layout' x).2 = (layout' y).2 := by
            rw [← layout'.injective.eq_iff, Prod.ext_iff]
          by_cases h1 : (layout' x).1 = (layout' y).1 <;>
            by_cases h2 : (layout' x).2 = (layout' y).2 <;>
            simp [G, Matrix.one_apply, hxy, h1, h2]
        have hGmul : ∀ A B, G (A * B) = G A * G B := fun A B => by
          change (Matrix.kronecker ((A * B).submatrix e_blk e_blk)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout' layout' =
            (Matrix.kronecker (A.submatrix e_blk e_blk)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout' layout' *
            (Matrix.kronecker (B.submatrix e_blk e_blk)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout' layout'
          rw [← Matrix.submatrix_mul_equiv A B e_blk e_blk e_blk,
            kronecker_mul_one (A.submatrix e_blk e_blk) (B.submatrix e_blk e_blk),
            Matrix.submatrix_mul_equiv _ _ layout' layout' layout']
        have hflat := preservesFalseSlice_flatMap O (if adj then circuitAdj c_5 else c_5)
          (compileC5StepUncontrolled layout') G hG1 hGmul
          fun s _ => compileC5StepUncontrolled_preserves O layout' s
        have hunit : G (FiniteOracleCircuit.unitary (if adj then circuitAdj c_5 else c_5) O) =
            (Matrix.kronecker (if adj then star ((c_5.unitary O).submatrix e_blk e_blk)
              else (c_5.unitary O).submatrix e_blk e_blk)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout' layout' := by
          dsimp [G]
          cases adj
          · rfl
          · simp only [↓reduceIte, circuitAdj_unitary, ← Matrix.star_eq_conjTranspose]
            rfl
        change PreservesFalseSlice _
          ((Matrix.kronecker (if adj then star ((c_5.unitary O).submatrix e_blk e_blk)
            else (c_5.unitary O).submatrix e_blk e_blk)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout' layout')
        rwa [hunit] at hflat
      · dsimp only [Fin.mk_one, Fin.isValue] at layout_step ⊢
        let layout' : Fin I_6 ≃ Qubits (Nat.clog 2 (N * N + N) + w) × Fin w_step := layout_step
        dsimp only [compileStep, compileQuery, FiniteOracleStep.mat, simO]
        exact compileQuery1_preserves hN O adj layout'
  | controlledQuery k _ adj w_step layout_step =>
      fin_cases k
      · dsimp only [Fin.zero_eta, Fin.isValue] at layout_step ⊢
        let layout' : Fin I_6 ≃ Bool × ((Qubits a_5 × Fin (N * N + N)) × Fin w_step) := layout_step
        dsimp only [compileStep, compileControlledQuery, FiniteOracleStep.mat, simO]
        let e_blk := Equiv.prodCongr (Equiv.refl (Qubits a_5)) (e_sys N)
        let G : Matrix (Qubits a_5 × (Fin N × Fin N ⊕ Fin N))
            (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)) ℂ → Matrix (Fin I_6) (Fin I_6) ℂ :=
          fun M => (controlled (Matrix.kronecker (M.submatrix e_blk e_blk)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout' layout'
        have hG1 : G 1 = 1 := by
          ext x y
          have hxy : x = y ↔ (layout' x).1 = (layout' y).1 ∧
              (layout' x).2.1 = (layout' y).2.1 ∧ (layout' x).2.2 = (layout' y).2.2 := by
            rw [← layout'.injective.eq_iff, Prod.ext_iff, Prod.ext_iff]
          cases hc1 : (layout' x).1 <;> cases hc2 : (layout' y).1 <;>
            by_cases h1a : (layout' x).2.1.1 = (layout' y).2.1.1 <;>
            by_cases h1b : (layout' x).2.1.2 = (layout' y).2.1.2 <;>
            by_cases h2 : (layout' x).2.2 = (layout' y).2.2 <;>
            simp [G, controlled, Matrix.of_apply, Matrix.one_apply, hxy, Prod.ext_iff,
              hc1, hc2, h1a, h1b, h2]
        have hGmul : ∀ A B, G (A * B) = G A * G B := fun A B => by
          change (controlled (Matrix.kronecker ((A * B).submatrix e_blk e_blk)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout' layout' =
            (controlled (Matrix.kronecker (A.submatrix e_blk e_blk)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout' layout' *
            (controlled (Matrix.kronecker (B.submatrix e_blk e_blk)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout' layout'
          rw [← Matrix.submatrix_mul_equiv A B e_blk e_blk e_blk,
            kronecker_mul_one (A.submatrix e_blk e_blk) (B.submatrix e_blk e_blk),
            controlled_mul_matrix, Matrix.submatrix_mul_equiv _ _ layout' layout' layout']
        have hflat := preservesFalseSlice_flatMap O (if adj then circuitAdj c_5 else c_5)
          (compileC5StepControlled layout') G hG1 hGmul
          fun s _ => compileC5StepControlled_preserves O layout' s
        have hunit : G (FiniteOracleCircuit.unitary (if adj then circuitAdj c_5 else c_5) O) =
            (controlled (Matrix.kronecker (if adj then star ((c_5.unitary O).submatrix e_blk e_blk)
              else (c_5.unitary O).submatrix e_blk e_blk)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout' layout' := by
          dsimp [G]
          cases adj
          · rfl
          · simp only [↓reduceIte, circuitAdj_unitary, ← Matrix.star_eq_conjTranspose]
            rfl
        change PreservesFalseSlice _
          ((controlled (Matrix.kronecker (if adj then star ((c_5.unitary O).submatrix e_blk e_blk)
            else (c_5.unitary O).submatrix e_blk e_blk)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout' layout')
        rwa [hunit] at hflat
      · dsimp only [Fin.mk_one, Fin.isValue] at layout_step ⊢
        let layout' : Fin I_6 ≃ Bool × (Qubits (Nat.clog 2 (N * N + N) + w) × Fin w_step) :=
          layout_step
        dsimp only [compileStep, compileControlledQuery, FiniteOracleStep.mat, simO]
        exact compileControlledQuery1_preserves hN O adj layout'

private def prependSteps {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (steps : List (FiniteOracleStep J ctl I))
    (next : RetainedOracle.QueryProgram J ctl I) :
    RetainedOracle.QueryProgram J ctl I :=
  steps.foldr RetainedOracle.QueryProgram.apply next

private lemma conjSuperop_mul {ι : Type*} [Fintype ι] (A B ρ : Matrix ι ι ℂ) :
    conjSuperop A (conjSuperop B ρ) = conjSuperop (A * B) ρ := by
  simp [conjSuperop, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma queryProgramLaw_prependSteps {r : ℕ} {J : Fin r → Type}
    [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool}
    {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (steps : FiniteOracleCircuit J ctl I) (next : RetainedOracle.QueryProgram J ctl I)
    (rho : Matrix I I ℂ) :
    RetainedOracle.queryProgramLaw O weight (prependSteps steps next) rho =
      (RetainedOracle.queryProgramLaw O weight next (conjSuperop (steps.unitary O) rho)).map
        fun leaf => (leaf.1, leaf.2 + (steps.map (stepWeight weight)).sum) := by
  induction steps generalizing rho with
  | nil => simp [prependSteps, FiniteOracleCircuit.unitary, conjSuperop]
  | cons s ss ih =>
      simp only [prependSteps, List.foldr_cons, RetainedOracle.queryProgramLaw]
      dsimp only [prependSteps] at ih
      rw [ih (conjSuperop (s.mat O) rho), List.map_map]
      have hunit : FiniteOracleCircuit.unitary (s :: ss) O =
          FiniteOracleCircuit.unitary ss O * s.mat O := by
        simp [FiniteOracleCircuit.unitary, List.prod_append]
      rw [hunit, conjSuperop_mul]
      refine List.map_congr_left fun leaf _ => ?_
      cases s <;>
        · simp only [Function.comp_apply, List.map_cons, List.sum_cons, stepWeight]
          congr 1
          omega

private def liftInstrument {I_6 outcomes : ℕ}
    (M : CopyMeasurements.QuantumInstrument (Fin I_6) (Fin outcomes)) :
    CopyMeasurements.QuantumInstrument (Fin (I_6 * 2)) (Fin outcomes) where
  multiplicity := M.multiplicity
  kraus o j := liftKnownU (M.kraus o j)
  complete := by
    have hmul : ∀ K : Matrix (Fin I_6) (Fin I_6) ℂ,
        (liftKnownU K)ᴴ * liftKnownU K = liftKnownU (Kᴴ * K) := by
      intro K
      have hstar : (liftKnownU K)ᴴ = liftKnownU Kᴴ := by
        ext a b
        by_cases h : (eIOf I_6 a).2 = (eIOf I_6 b).2
        · simp [liftKnownU, Matrix.conjTranspose_apply, Matrix.one_apply, h]
        · simp [liftKnownU, Matrix.conjTranspose_apply, h, Ne.symm h]
      rw [hstar]
      unfold liftKnownU
      rw [Matrix.submatrix_mul_equiv _ _ (eIOf I_6) (eIOf I_6) (eIOf I_6), ← kronecker_mul_one]
    simp_rw [hmul]
    have hlin : ∑ o : Fin outcomes, ∑ j : Fin (M.multiplicity o),
        liftKnownU ((M.kraus o j)ᴴ * M.kraus o j) =
        liftKnownU (∑ o : Fin outcomes, ∑ j : Fin (M.multiplicity o),
          (M.kraus o j)ᴴ * M.kraus o j) := by
      ext x y
      simp [liftKnownU, Matrix.sum_apply, Finset.sum_mul]
    rw [hlin, M.complete]
    ext x y
    simp only [liftKnownU, Matrix.submatrix_apply, Matrix.one_apply, kronecker_apply']
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : eIOf I_6 x ≠ eIOf I_6 y := fun h => hxy ((eIOf I_6).injective h)
      by_cases h1 : (eIOf I_6 x).1 = (eIOf I_6 y).1 <;>
        by_cases h2 : (eIOf I_6 x).2 = (eIOf I_6 y).2
      · exfalso; exact hne (Prod.ext h1 h2)
      · simp [hxy, h2]
      · simp [hxy, h1]
      · simp [hxy, h1]

private lemma liftInstrument_branch {I_6 outcomes : ℕ}
    (M : CopyMeasurements.QuantumInstrument (Fin I_6) (Fin outcomes))
    (o : Fin outcomes) (ρ : Matrix (Fin I_6) (Fin I_6) ℂ) :
    CopyMeasurements.instrumentBranch (liftInstrument M) o (liftRho ρ) =
      liftRho (CopyMeasurements.instrumentBranch M o ρ) := by
  simp only [CopyMeasurements.instrumentBranch, krausApply, liftInstrument]
  have hterm : ∀ j : Fin (M.multiplicity o),
      liftKnownU (M.kraus o j) * liftRho ρ * (liftKnownU (M.kraus o j))ᴴ =
        liftRho (M.kraus o j * ρ * (M.kraus o j)ᴴ) := fun j =>
    preservesFalseSlice_conjSuperop (liftKnownU_preserves (M.kraus o j)) ρ
  simp_rw [hterm]
  ext x y
  simp only [liftRho, Matrix.submatrix_apply, kronecker_apply', Matrix.sum_apply, Finset.sum_mul]; rfl

private def compileProgram {N b w a_5 I_6 : ℕ} (hN : 0 < N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N))) :
    RetainedOracle.QueryProgram (BlockQLSPRegs a_5 (N * N + N) w) (fun _ => true) (Fin I_6) →
    RetainedOracle.QueryProgram (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_6 * 2))
  | .halt success => .halt success
  | .apply step next => prependSteps (compileStep hN c_5 step) (compileProgram hN c_5 next)
  | .instrument outcomes M next =>
      .instrument outcomes (liftInstrument M) fun o => compileProgram hN c_5 (next o)

private lemma queryProgramLaw_compileProgram_zero {N b w a_5 I_6 : ℕ} (hN : 0 < N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)))
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (Q : RetainedOracle.QueryProgram (BlockQLSPRegs a_5 (N * N + N) w) (fun _ => true) (Fin I_6))
    (ρ : Matrix (Fin I_6) (Fin I_6) ℂ) :
    RetainedOracle.queryProgramLaw O (fun _ => 0) (compileProgram hN c_5 Q) (liftRho ρ) =
      (RetainedOracle.queryProgramLaw (simO hN (c_5.unitary O) (O 4)) (fun _ => 0) Q ρ).map
        fun leaf => ((leaf.1.1, liftRho leaf.1.2), 0) := by
  induction Q generalizing ρ with
  | halt success => simp [compileProgram, RetainedOracle.queryProgramLaw]
  | apply step next ih =>
      simp only [compileProgram, RetainedOracle.queryProgramLaw]
      rw [queryProgramLaw_prependSteps,
        preservesFalseSlice_conjSuperop (compileStep_preserves hN c_5 O step) ρ,
        ih (conjSuperop (step.mat (simO hN (c_5.unitary O) (O 4))) ρ), List.map_map, List.map_map]
      refine List.map_congr_left fun leaf _ => ?_
      have hsum0 : ((compileStep hN c_5 step).map (stepWeight (fun _ => 0))).sum = 0 := by
        have hmap : (compileStep hN c_5 step).map (stepWeight (fun _ => 0)) =
            (compileStep hN c_5 step).map (fun _ => 0) :=
          List.map_congr_left fun s _ => by cases s <;> rfl
        rw [hmap]
        simp
      cases step <;> simp [hsum0]
  | instrument outcomes M next ih =>
      simp only [compileProgram, RetainedOracle.queryProgramLaw, List.map_flatMap]
      congr 1
      ext o
      rw [liftInstrument_branch, ih]

private lemma queryProgramLaw_compileProgram_le {N b w a_5 I_6 C_5 : ℕ} (hN : 0 < N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)))
    (hc5 : matrixQueries c_5 ≤ C_5)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (Q : RetainedOracle.QueryProgram (BlockQLSPRegs a_5 (N * N + N) w) (fun _ => true) (Fin I_6))
    (ρ : Matrix (Fin I_6) (Fin I_6) ℂ) :
    ∀ leaf₁ ∈ RetainedOracle.queryProgramLaw O (fun k => if k = 4 then 0 else 1)
        (compileProgram hN c_5 Q) (liftRho ρ),
      ∃ leaf₂ ∈ RetainedOracle.queryProgramLaw (simO hN (c_5.unitary O) (O 4)) (fun _ => 1) Q ρ,
        leaf₁.1.2 = liftRho leaf₂.1.2 ∧ leaf₁.2 ≤ C_5 * leaf₂.2 := by
  let wt : Fin 5 → ℕ := fun k => if k = 4 then 0 else 1
  induction Q generalizing ρ with
  | halt success =>
      intro leaf₁ hmem
      simp only [compileProgram, RetainedOracle.queryProgramLaw, List.mem_singleton] at hmem
      subst hmem
      exact ⟨((success, ρ), 0), by simp [RetainedOracle.queryProgramLaw], rfl, by simp⟩
  | apply step next ih =>
      intro leaf₁ hmem
      dsimp only [compileProgram] at hmem
      rw [queryProgramLaw_prependSteps,
        preservesFalseSlice_conjSuperop (compileStep_preserves hN c_5 O step) ρ,
        List.mem_map] at hmem
      rcases hmem with ⟨leaf', hleaf', rfl⟩
      obtain ⟨leaf₂', hleaf₂', hmat, hwt⟩ := ih (conjSuperop (step.mat (simO hN (c_5.unitary O) (O 4))) ρ) leaf' hleaf'
      have hsw_le := compileStep_weight_le hN c_5 hc5 step
      refine ⟨(leaf₂'.1, leaf₂'.2 + stepWeight (fun _ => 1) step), ?_, hmat, ?_⟩
      · simp only [RetainedOracle.queryProgramLaw, List.mem_map]
        refine ⟨leaf₂', hleaf₂', ?_⟩
        cases step <;> rfl
      · dsimp only
        calc leaf'.2 + ((compileStep hN c_5 step).map (stepWeight wt)).sum
            ≤ C_5 * leaf₂'.2 + C_5 * stepWeight (fun _ => 1) step := add_le_add hwt hsw_le
          _ = C_5 * (leaf₂'.2 + stepWeight (fun _ => 1) step) := (Nat.mul_add C_5 _ _).symm
  | instrument outcomes M next ih =>
      intro leaf₁ hmem
      simp only [compileProgram, RetainedOracle.queryProgramLaw, List.mem_flatMap,
        List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨o, ho⟩
      rw [liftInstrument_branch] at ho
      obtain ⟨leaf₂, hleaf₂, hmat, hwt⟩ := ih o (CopyMeasurements.instrumentBranch M o ρ) leaf₁ ho
      refine ⟨leaf₂, ?_, hmat, hwt⟩
      simp only [RetainedOracle.queryProgramLaw, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨o, hleaf₂⟩

private lemma foldl_max_le {α : Type*} (f : α → ℕ) (l : List α) (acc B : ℕ)
    (hacc : acc ≤ B) (hl : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun m x => max m (f x)) acc ≤ B := by
  induction l generalizing acc with
  | nil => simpa using hacc
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact ih (max acc (f x)) (max_le hacc (hl x List.mem_cons_self))
        fun y hy => hl y (List.mem_cons_of_mem x hy)

private lemma le_foldl_max_init {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun m y => max m (f y)) init := by
  induction l generalizing init with
  | nil => simp
  | cons y ys ih =>
      simp only [List.foldl_cons]
      exact le_trans (le_max_left init (f y)) (ih (max init (f y)))

private lemma le_foldl_max {α : Type*} (f : α → ℕ) (l : List α) (acc : ℕ) :
    ∀ x ∈ l, f x ≤ l.foldl (fun m y => max m (f y)) acc := by
  induction l generalizing acc with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
      intro x hx
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right acc (f x)) (le_foldl_max_init f ys (max acc (f x)))
      · exact ih (max acc (f y)) x hx'

private lemma worstCaseQueries_compileProgram_le {N b w a_5 I_6 C_5 : ℕ} (hN : 0 < N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)))
    (hc5 : matrixQueries c_5 ≤ C_5)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (P_6 : RetainedOracle.QueryProgram (BlockQLSPRegs a_5 (N * N + N) w) (fun _ => true) (Fin I_6))
    (ρ : Matrix (Fin I_6) (Fin I_6) ℂ) :
    RetainedOracle.worstCaseQueries (compileProgram hN c_5 P_6) O (fun k => if k = 4 then 0 else 1)
        (liftRho ρ) ≤
      C_5 * RetainedOracle.worstCaseQueries P_6 (simO hN (c_5.unitary O) (O 4)) (fun _ => 1) ρ := by
  unfold RetainedOracle.worstCaseQueries
  refine foldl_max_le (fun leaf : RetainedOracle.QueryLeaf (Fin (I_6 * 2)) => leaf.2)
    _ 0 _ (Nat.zero_le _) fun leaf₁ hmem => ?_
  rw [List.mem_filter] at hmem
  rcases hmem with ⟨hmem1, hpos1⟩
  obtain ⟨leaf₂, hmem2, hmat, hwt⟩ := queryProgramLaw_compileProgram_le hN c_5 hc5 O P_6 ρ leaf₁ hmem1
  have hpos2 : decide (0 < leaf₂.1.2.trace.re) = true := by
    have htr : leaf₁.1.2.trace.re = leaf₂.1.2.trace.re := by rw [hmat, liftRho_trace]
    rwa [← htr]
  have hmem2' : leaf₂ ∈ (RetainedOracle.queryProgramLaw (simO hN (c_5.unitary O) (O 4))
      (fun _ => 1) P_6 ρ).filter (fun leaf => decide (0 < leaf.1.2.trace.re)) :=
    List.mem_filter.mpr ⟨hmem2, hpos2⟩
  have hle2 := le_foldl_max (fun leaf : RetainedOracle.QueryLeaf (Fin I_6) => leaf.2) _ 0 leaf₂ hmem2'
  exact le_trans hwt (Nat.mul_le_mul_left C_5 hle2)

/-! ## Section 4: Postselection, Reset Instrument, and Six-Trial Boost -/

private lemma sum_map_finRange {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
        List.map_map, Function.comp_def, ih]

private def sumLeaves {I : Type} [Fintype I] [DecidableEq I]
    (b : Bool) (l : List (RetainedOracle.QueryLeaf I)) : Matrix I I ℂ :=
  (l.map fun leaf => if leaf.1.1 = b then leaf.1.2 else 0).sum

private lemma sumLeaves_append {I : Type} [Fintype I] [DecidableEq I]
    (b : Bool) (l₁ l₂ : List (RetainedOracle.QueryLeaf I)) :
    sumLeaves b (l₁ ++ l₂) = sumLeaves b l₁ + sumLeaves b l₂ := by
  simp [sumLeaves, List.map_append, List.sum_append]

private lemma sumLeaves_flatMap {I : Type} {α : Type*} [Fintype I] [DecidableEq I]
    (b : Bool) (l : List α) (f : α → List (RetainedOracle.QueryLeaf I)) :
    sumLeaves b (l.flatMap f) = (l.map fun a => sumLeaves b (f a)).sum := by
  induction l with
  | nil => simp [sumLeaves]
  | cons x xs ih => simp [List.flatMap_cons, sumLeaves_append, ih]

private lemma queryProgramLaw_smul {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ) (c : ℂ)
    (P : RetainedOracle.QueryProgram J ctl I) (ρ : Matrix I I ℂ) :
    RetainedOracle.queryProgramLaw O weight P (c • ρ) =
      (RetainedOracle.queryProgramLaw O weight P ρ).map
        fun leaf => ((leaf.1.1, c • leaf.1.2), leaf.2) := by
  induction P generalizing ρ with
  | halt b => simp [RetainedOracle.queryProgramLaw]
  | apply step next ih =>
      simp only [RetainedOracle.queryProgramLaw]
      have hc : conjSuperop (step.mat O) (c • ρ) = c • conjSuperop (step.mat O) ρ := by
        simp [conjSuperop]
      rw [hc, ih (conjSuperop (step.mat O) ρ), List.map_map, List.map_map]
      rfl
  | instrument outcomes M next ih =>
      simp only [RetainedOracle.queryProgramLaw, List.map_flatMap]
      congr 1
      ext o
      have hc : CopyMeasurements.instrumentBranch M o (c • ρ) =
          c • CopyMeasurements.instrumentBranch M o ρ := by
        simp only [CopyMeasurements.instrumentBranch, krausApply, Matrix.mul_smul, Matrix.smul_mul,
          Finset.smul_sum]
      rw [hc, ih]

private lemma sumLeaves_smul {I : Type} [Fintype I] [DecidableEq I]
    (b : Bool) (c : ℂ) (l : List (RetainedOracle.QueryLeaf I)) :
    sumLeaves b (l.map fun leaf => ((leaf.1.1, c • leaf.1.2), leaf.2)) = c • sumLeaves b l := by
  induction l with
  | nil => simp [sumLeaves]
  | cons x xs ih =>
      simp only [List.map_cons, sumLeaves] at ih ⊢
      simp only [List.sum_cons]
      rw [ih, smul_add]
      split_ifs <;> simp

private lemma queryProgramLaw_posSemidef {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (P : RetainedOracle.QueryProgram J ctl I) {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) :
    ∀ leaf ∈ RetainedOracle.queryProgramLaw O weight P ρ, leaf.1.2.PosSemidef := by
  induction P generalizing ρ with
  | halt b =>
      intro leaf hmem
      simp only [RetainedOracle.queryProgramLaw, List.mem_singleton] at hmem
      subst hmem
      exact hρ
  | apply step next ih =>
      intro leaf hmem
      simp only [RetainedOracle.queryProgramLaw, List.mem_map] at hmem
      rcases hmem with ⟨leaf', hleaf', rfl⟩
      exact ih (hρ.mul_mul_conjTranspose_same (step.mat O)) leaf' hleaf'
  | instrument outcomes M next ih =>
      intro leaf hmem
      simp only [RetainedOracle.queryProgramLaw, List.mem_flatMap, List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨o, ho⟩
      have hbr : (CopyMeasurements.instrumentBranch M o ρ).PosSemidef := by
        simp only [CopyMeasurements.instrumentBranch, krausApply]
        refine Finset.sum_induction _ (fun X : Matrix I I ℂ => X.PosSemidef)
          (fun _ _ ha hb => ha.add hb)
          Matrix.PosSemidef.zero fun j _ => hρ.mul_mul_conjTranspose_same (M.kraus o j)
      exact ih o hbr leaf ho

private lemma list_sum_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    (l : List (Matrix I I ℂ)) (hl : ∀ X ∈ l, X.PosSemidef) :
    l.sum.PosSemidef := by
  induction l with
  | nil => exact Matrix.PosSemidef.zero
  | cons X Xs ih =>
      simp only [List.sum_cons]
      exact (hl X List.mem_cons_self).add
        (ih fun Y hY => hl Y (List.mem_cons_of_mem X hY))

private lemma retainedOutput_posSemidef {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    {N w : ℕ} (layout : I ≃ Fin N × Fin w)
    (P : RetainedOracle.QueryProgram J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (b : Bool) :
    (RetainedOracle.retainedOutput layout P O ρ b).PosSemidef := by
  unfold RetainedOracle.retainedOutput
  have hsum_psd : ((RetainedOracle.queryProgramLaw O (fun _ => 0) P ρ).map
      fun leaf : RetainedOracle.QueryLeaf I => if leaf.1.1 = b then leaf.1.2 else 0).sum.PosSemidef := by
    have hlist : ∀ X ∈ ((RetainedOracle.queryProgramLaw O (fun _ => 0) P ρ).map
        fun leaf : RetainedOracle.QueryLeaf I => if leaf.1.1 = b then leaf.1.2 else 0),
        X.PosSemidef := by
      intro X hX
      rw [List.mem_map] at hX
      rcases hX with ⟨leaf, hleaf, rfl⟩
      split_ifs
      · exact queryProgramLaw_posSemidef O (fun _ => 0) P hρ leaf hleaf
      · exact Matrix.PosSemidef.zero
    exact list_sum_posSemidef _ hlist
  set S := ((RetainedOracle.queryProgramLaw O (fun _ => 0) P ρ).map
    fun leaf : RetainedOracle.QueryLeaf I => if leaf.1.1 = b then leaf.1.2 else 0).sum
  let K : Fin w → Matrix (Fin N) I ℂ := fun j => Matrix.of fun i x => if layout x = (i, j) then 1 else 0
  have htr_eq : traceRight (S.submatrix layout.symm layout.symm) = ∑ j : Fin w, K j * S * (K j)ᴴ := by
    ext i₁ i₂
    simp only [traceRight, Matrix.of_apply, Matrix.submatrix_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, K]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (layout.symm (i₂, j))]
    · rw [Finset.sum_eq_single (layout.symm (i₁, j))]
      · simp
      · intro y _ hy
        have hne : layout y ≠ (i₁, j) := fun h => hy (layout.injective (by rw [h, Equiv.apply_symm_apply]))
        simp [hne]
      · intro hy; exact False.elim (hy (Finset.mem_univ _))
    · intro x _ hx
      have hne : layout x ≠ (i₂, j) := fun h => hx (layout.injective (by rw [h, Equiv.apply_symm_apply]))
      simp [hne]
    · intro hx; exact False.elim (hx (Finset.mem_univ _))
  rw [htr_eq]
  exact Finset.sum_induction _ (fun X : Matrix (Fin N) (Fin N) ℂ => X.PosSemidef)
    (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero fun j _ => hsum_psd.mul_mul_conjTranspose_same (K j)

private lemma queryProgramLaw_trace_sum {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    (hO : ∀ k, O k ∈ Matrix.unitaryGroup (J k) ℂ)
    (P : RetainedOracle.QueryProgram J ctl I) (ρ : Matrix I I ℂ) :
    ((RetainedOracle.queryProgramLaw O (fun _ => 0) P ρ).map
        (fun leaf : RetainedOracle.QueryLeaf I => leaf.1.2)).sum.trace =
      ρ.trace := by
  induction P generalizing ρ with
  | halt b => simp [RetainedOracle.queryProgramLaw]
  | apply step next ih =>
      simp only [RetainedOracle.queryProgramLaw]
      have hstep : step.mat O ∈ Matrix.unitaryGroup I ℂ := by
        cases step with
        | known U => exact U.2
        | query k adj w l =>
            have hk : (if adj then star (O k) else O k) ∈ Matrix.unitaryGroup (J k) ℂ := by
              cases adj <;> simp [hO k]
            exact submatrix_mem_unitary l (kronecker_mem_unitary hk (one_mem _))
        | controlledQuery k _ adj w l =>
            have hk : (if adj then star (O k) else O k) ∈ Matrix.unitaryGroup (J k) ℂ := by
              cases adj <;> simp [hO k]
            exact submatrix_mem_unitary l (controlled_mem_unitary (kronecker_mem_unitary hk (one_mem _)))
      have heq : ∀ (l : List (RetainedOracle.QueryLeaf I)) (c : ℕ),
          (l.map fun leaf => (leaf.1, leaf.2 + c)).map (fun leaf => leaf.1.2) =
            l.map fun leaf => leaf.1.2 := fun l c => by
        induction l with
        | nil => rfl
        | cons x xs ihx => simp [ihx]
      rw [heq, ih (conjSuperop (step.mat O) ρ)]
      exact trace_conj_unitary hstep ρ
  | instrument outcomes M next ih =>
      simp only [RetainedOracle.queryProgramLaw, List.map_flatMap]
      have hflat : ∀ (l : List (Fin outcomes)) (f : Fin outcomes → List (Matrix I I ℂ)),
          (l.flatMap f).sum.trace = (l.map fun o => (f o).sum.trace).sum := by
        intro l f
        induction l with
        | nil => simp
        | cons x xs ihx => simp [List.flatMap_cons, List.sum_append, Matrix.trace_add, ihx]
      rw [hflat]
      have hcongr : ((List.finRange outcomes).map fun o =>
          ((RetainedOracle.queryProgramLaw O (fun _ => 0) (next o)
            (CopyMeasurements.instrumentBranch M o ρ)).map
            (fun leaf : RetainedOracle.QueryLeaf I => leaf.1.2)).sum.trace) =
          ((List.finRange outcomes).map fun o => (CopyMeasurements.instrumentBranch M o ρ).trace) :=
        List.map_congr_left fun o _ => ih o (CopyMeasurements.instrumentBranch M o ρ)
      rw [hcongr, sum_map_finRange]
      have htr : ∑ o : Fin outcomes, (CopyMeasurements.instrumentBranch M o ρ).trace =
          ((∑ o : Fin outcomes, ∑ j : Fin (M.multiplicity o), (M.kraus o j)ᴴ * M.kraus o j) * ρ).trace := by
        simp only [CopyMeasurements.instrumentBranch, krausApply, Matrix.sum_mul]
        rw [Matrix.trace_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Matrix.trace_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.trace_mul_cycle]
      rw [htr, M.complete, one_mul]

private lemma traceRight_submatrix_trace {I : Type*} [Fintype I] [DecidableEq I] {N w : ℕ}
    (layout : I ≃ Fin N × Fin w) (S : Matrix I I ℂ) :
    (traceRight (S.submatrix layout.symm layout.symm)).trace = S.trace := by
  simp only [Matrix.trace, Matrix.diag, traceRight, Matrix.of_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_prod_type (f := fun p : Fin N × Fin w => S (layout.symm p) (layout.symm p))]
  exact Fintype.sum_equiv layout.symm _ _ fun _ => rfl

private lemma retainedOutput_trace_add {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    {N w : ℕ} (layout : I ≃ Fin N × Fin w)
    (P : RetainedOracle.QueryProgram J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    (hO : ∀ k, O k ∈ Matrix.unitaryGroup (J k) ℂ) (ρ : Matrix I I ℂ) :
    (RetainedOracle.retainedOutput layout P O ρ true).trace.re +
      (RetainedOracle.retainedOutput layout P O ρ false).trace.re = ρ.trace.re := by
  unfold RetainedOracle.retainedOutput
  rw [traceRight_submatrix_trace, traceRight_submatrix_trace, ← Complex.add_re, ← Matrix.trace_add]
  have hsum : ∀ l : List (RetainedOracle.QueryLeaf I),
      sumLeaves true l + sumLeaves false l = (l.map fun leaf => leaf.1.2).sum := by
    intro l
    induction l with
    | nil => simp [sumLeaves]
    | cons x xs ih =>
        simp only [sumLeaves, List.map_cons, List.sum_cons] at ih ⊢
        cases x.1.1 <;> simp <;> rw [← ih] <;> abel
  change (sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0) P ρ) +
      sumLeaves false (RetainedOracle.queryProgramLaw O (fun _ => 0) P ρ)).trace.re = ρ.trace.re
  rw [hsum, queryProgramLaw_trace_sum O hO P ρ]

private def postselectProj {N I_6 work_6 : ℕ}
    (layout_6 : Fin I_6 ≃ Fin (N * N + N) × Fin work_6) (keepInr : Bool) :
    Matrix (Fin (I_6 * 2)) (Fin (I_6 * 2)) ℂ :=
  Matrix.diagonal fun x =>
    if (e_sys N (layout_6 (eIOf I_6 x).1).1).isRight = keepInr then 1 else 0

private def postselectInst {N I_6 work_6 : ℕ}
    (layout_6 : Fin I_6 ≃ Fin (N * N + N) × Fin work_6) :
    CopyMeasurements.QuantumInstrument (Fin (I_6 * 2)) (Fin 2) where
  multiplicity := fun _ => 1
  kraus o _ := if o = 0 then postselectProj layout_6 true else postselectProj layout_6 false
  complete := by
    ext x y
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Fin.isValue, ↓reduceIte, h10, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, postselectProj, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single x (fun z _ hzx => by simp [hzx])
          (fun hx => False.elim (hx (Finset.mem_univ _))),
        Finset.sum_eq_single x (fun z _ hzx => by simp [hzx])
          (fun hx => False.elim (hx (Finset.mem_univ _)))]
      cases e_sys N (layout_6 (eIOf I_6 x).1).1 <;> simp
    · simp only [hxy, ↓reduceIte]
      rw [Finset.sum_eq_zero (fun z _ => by by_cases hzx : z = x <;> simp [hzx, hxy]),
        Finset.sum_eq_zero (fun z _ => by by_cases hzx : z = x <;> simp [hzx, hxy]),
        add_zero]

private def replaceHaltTrue {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (M_ps : CopyMeasurements.QuantumInstrument I (Fin 2)) :
    RetainedOracle.QueryProgram J ctl I → RetainedOracle.QueryProgram J ctl I
  | .halt true => .instrument 2 M_ps fun o => if o = 0 then .halt true else .halt false
  | .halt false => .halt false
  | .apply step next => .apply step (replaceHaltTrue M_ps next)
  | .instrument outcomes M next =>
      .instrument outcomes M fun o => replaceHaltTrue M_ps (next o)

private lemma sumLeaves_true_replaceHaltTrue {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool}
    {N I_6 work_6 : ℕ} (layout_6 : Fin I_6 ≃ Fin (N * N + N) × Fin work_6)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    (Q : RetainedOracle.QueryProgram J ctl (Fin (I_6 * 2)))
    (ρ : Matrix (Fin (I_6 * 2)) (Fin (I_6 * 2)) ℂ) :
    sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0)
        (replaceHaltTrue (postselectInst layout_6) Q) ρ) =
      postselectProj layout_6 true *
        sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0) Q ρ) *
        (postselectProj layout_6 true)ᴴ := by
  let P := postselectProj layout_6 true
  induction Q generalizing ρ with
  | halt b =>
      cases b
      · simp [replaceHaltTrue, RetainedOracle.queryProgramLaw, sumLeaves]
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [replaceHaltTrue, RetainedOracle.queryProgramLaw]
        rw [show List.finRange 2 = [0, 1] from rfl]
        simp [RetainedOracle.queryProgramLaw, sumLeaves, CopyMeasurements.instrumentBranch,
          krausApply, postselectInst, h10]
        erw [Finset.card_univ, Fintype.card_fin]
        simp
  | apply step next ih =>
      simp only [replaceHaltTrue, RetainedOracle.queryProgramLaw]
      have hmap : ∀ (l : List (RetainedOracle.QueryLeaf (Fin (I_6 * 2)))) (c : ℕ),
          sumLeaves true (l.map fun leaf => (leaf.1, leaf.2 + c)) = sumLeaves true l := by
        intro l c
        induction l with
        | nil => rfl
        | cons x xs ihx =>
            dsimp only [sumLeaves] at ihx ⊢
            simp only [List.map_cons, List.sum_cons, ihx]
      rw [hmap, hmap, ih]
  | instrument outcomes M next ih =>
      simp only [replaceHaltTrue, RetainedOracle.queryProgramLaw]
      rw [sumLeaves_flatMap, sumLeaves_flatMap]
      have hcongr : ((List.finRange outcomes).map fun o =>
          sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0)
            (replaceHaltTrue (postselectInst layout_6) (next o))
            (CopyMeasurements.instrumentBranch M o ρ))) =
          ((List.finRange outcomes).map fun o =>
            P * sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0) (next o)
              (CopyMeasurements.instrumentBranch M o ρ)) * Pᴴ) :=
        List.map_congr_left fun o _ => ih o (CopyMeasurements.instrumentBranch M o ρ)
      rw [hcongr, sum_map_finRange, sum_map_finRange, Matrix.mul_sum, Matrix.sum_mul]

private lemma worstCaseQueries_replaceHaltTrue_le_aux {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool}
    {N I_6 work_6 : ℕ} (layout_6 : Fin I_6 ≃ Fin (N * N + N) × Fin work_6)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (Q : RetainedOracle.QueryProgram J ctl (Fin (I_6 * 2)))
    {ρ : Matrix (Fin (I_6 * 2)) (Fin (I_6 * 2)) ℂ} (hρ : ρ.PosSemidef) (k B : ℕ)
    (hB : ∀ leaf ∈ RetainedOracle.queryProgramLaw O weight Q ρ,
      0 < leaf.1.2.trace.re → leaf.2 + k ≤ B) :
    ∀ leaf ∈ RetainedOracle.queryProgramLaw O weight (replaceHaltTrue (postselectInst layout_6) Q) ρ,
      0 < leaf.1.2.trace.re → leaf.2 + k ≤ B := by
  induction Q generalizing ρ k with
  | halt b =>
      cases b
      · exact hB
      · intro leaf hmem hpos
        simp only [replaceHaltTrue, RetainedOracle.queryProgramLaw, List.mem_flatMap,
          List.mem_finRange, true_and] at hmem
        rcases hmem with ⟨o, ho⟩
        have htr_pos : 0 < ρ.trace.re := by
          by_contra hle
          have hle0 : ρ.trace.re = 0 := by
            have htr_nonneg : 0 ≤ ρ.trace := hρ.trace_nonneg
            linarith [(Complex.nonneg_iff.mp htr_nonneg).1]
          have htr_zero : ρ.trace = 0 := Complex.ext hle0 (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm
          have hρ0 : ρ = 0 := hρ.trace_eq_zero_iff.mp htr_zero
          fin_cases o <;>
            simp [RetainedOracle.queryProgramLaw, CopyMeasurements.instrumentBranch,
              krausApply, hρ0] at ho <;>
            subst ho <;>
            simp at hpos
        have h0 := hB ((true, ρ), 0) (by simp [RetainedOracle.queryProgramLaw]) htr_pos
        fin_cases o <;> simp [RetainedOracle.queryProgramLaw] at ho <;> subst ho <;> exact h0
  | apply step next ih =>
      intro leaf hmem hpos
      simp only [replaceHaltTrue, RetainedOracle.queryProgramLaw, List.mem_map] at hmem
      rcases hmem with ⟨leaf', hleaf', rfl⟩
      let w_s := match step with
        | .known _ => 0
        | .query k _ _ _ => weight k
        | .controlledQuery k _ _ _ _ => weight k
      have hnext := ih (hρ.mul_mul_conjTranspose_same (step.mat O)) (k + w_s) (fun l hl hlpos => by
        have h1 := hB (l.1, l.2 + w_s) (by
          simp only [RetainedOracle.queryProgramLaw, List.mem_map]
          refine ⟨l, hl, ?_⟩
          cases step <;> rfl) hlpos
        cases step <;> dsimp only [w_s] at h1 ⊢ <;> omega) leaf' hleaf' hpos
      cases step <;> dsimp only [w_s] at hnext ⊢ <;> omega
  | instrument outcomes M next ih =>
      intro leaf hmem hpos
      simp only [replaceHaltTrue, RetainedOracle.queryProgramLaw, List.mem_flatMap,
        List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨o, ho⟩
      have hbr : (CopyMeasurements.instrumentBranch M o ρ).PosSemidef := by
        simp only [CopyMeasurements.instrumentBranch, krausApply]
        refine Finset.sum_induction _ (fun X : Matrix (Fin (I_6 * 2)) (Fin (I_6 * 2)) ℂ => X.PosSemidef)
          (fun _ _ ha hb => ha.add hb)
          Matrix.PosSemidef.zero fun j _ => hρ.mul_mul_conjTranspose_same (M.kraus o j)
      exact ih o hbr k (fun l hl hlpos => hB l (by
        simp only [RetainedOracle.queryProgramLaw, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨o, hl⟩) hlpos) leaf ho hpos

private lemma worstCaseQueries_replaceHaltTrue_le {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool}
    {N I_6 work_6 : ℕ} (layout_6 : Fin I_6 ≃ Fin (N * N + N) × Fin work_6)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (Q : RetainedOracle.QueryProgram J ctl (Fin (I_6 * 2)))
    {ρ : Matrix (Fin (I_6 * 2)) (Fin (I_6 * 2)) ℂ} (hρ : ρ.PosSemidef) :
    RetainedOracle.worstCaseQueries (replaceHaltTrue (postselectInst layout_6) Q) O weight ρ ≤
      RetainedOracle.worstCaseQueries Q O weight ρ := by
  unfold RetainedOracle.worstCaseQueries
  refine foldl_max_le (fun leaf : RetainedOracle.QueryLeaf (Fin (I_6 * 2)) => leaf.2) _ 0 _
    (Nat.zero_le _) fun leaf hmem => ?_
  rw [List.mem_filter] at hmem
  rcases hmem with ⟨hmem1, hpos1⟩
  have hB' : ∀ l ∈ RetainedOracle.queryProgramLaw O weight Q ρ,
      0 < l.1.2.trace.re → l.2 + 0 ≤
        ((RetainedOracle.queryProgramLaw O weight Q ρ).filter fun x => decide (0 < x.1.2.trace.re)).foldl
          (fun m x => max m x.2) 0 := fun l hl hlpos => by
    rw [add_zero]
    exact le_foldl_max (fun x : RetainedOracle.QueryLeaf (Fin (I_6 * 2)) => x.2) _ 0 l
      (List.mem_filter.mpr ⟨hl, decide_eq_true hlpos⟩)
  have hres := worstCaseQueries_replaceHaltTrue_le_aux layout_6 O weight Q hρ 0 _ hB' leaf hmem1
    (of_decide_eq_true hpos1)
  simpa using hres

private def finalLayout {N I_6 work_6 : ℕ}
    (layout_6 : Fin I_6 ≃ Fin (N * N + N) × Fin work_6) :
    Fin (I_6 * 2) ≃ Fin N × Fin ((N + 1) * work_6 * 2) :=
  (eIOf I_6).trans
    ((Equiv.prodCongr
      (layout_6.trans (Equiv.prodCongr (e_N1N N) (Equiv.refl (Fin work_6))))
      (Equiv.refl Bool)).trans
      ⟨fun ⟨⟨⟨t, i⟩, wh⟩, anc⟩ =>
        (i, finProdFinEquiv (finProdFinEquiv (t, wh), finTwoEquiv.symm anc)),
       fun ⟨i, f3⟩ =>
         let p := finProdFinEquiv.symm f3
         let q := finProdFinEquiv.symm p.1
         (((q.1, i), q.2), finTwoEquiv p.2),
       fun ⟨⟨⟨t, i⟩, wh⟩, anc⟩ => by
         dsimp only
         simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply],
       fun ⟨i, f3⟩ => by
         dsimp only
         simp only [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply]⟩)

private lemma retainedOutput_postselect_compile {N b w a_5 I_6 work_6 : ℕ} (hN : 0 < N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)))
    (layout_6 : Fin I_6 ≃ Fin (N * N + N) × Fin work_6)
    (P_6 : RetainedOracle.QueryProgram (BlockQLSPRegs a_5 (N * N + N) w) (fun _ => true) (Fin I_6))
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (ρ_6 : Matrix (Fin I_6) (Fin I_6) ℂ) :
    let P_1 := replaceHaltTrue (postselectInst layout_6) (compileProgram hN c_5 P_6)
    RetainedOracle.retainedOutput (finalLayout layout_6) P_1 O (liftRho ρ_6) true =
      projInr (e_sys N) (RetainedOracle.retainedOutput layout_6 P_6
        (simO hN (c_5.unitary O) (O 4)) ρ_6 true) := by
  intro P_1
  unfold RetainedOracle.retainedOutput
  have hsum_true :
      sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0) P_1 (liftRho ρ_6)) =
      postselectProj layout_6 true *
        liftRho (sumLeaves true (RetainedOracle.queryProgramLaw (simO hN (c_5.unitary O) (O 4))
          (fun _ => 0) P_6 ρ_6)) *
        (postselectProj layout_6 true)ᴴ := by
    change sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0)
      (replaceHaltTrue (postselectInst layout_6) (compileProgram hN c_5 P_6)) (liftRho ρ_6)) = _
    rw [sumLeaves_true_replaceHaltTrue layout_6 O (compileProgram hN c_5 P_6) (liftRho ρ_6)]
    rw [queryProgramLaw_compileProgram_zero hN c_5 O P_6 ρ_6]
    have hsum_map : ∀ l : List (RetainedOracle.QueryLeaf (Fin I_6)),
        sumLeaves true (l.map fun leaf => ((leaf.1.1, liftRho leaf.1.2), 0)) =
        liftRho (sumLeaves true l) := by
      intro l
      induction l with
      | nil => simp [sumLeaves, liftRho_zero]
      | cons x xs ih =>
          simp only [sumLeaves, List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]
          split_ifs <;> simp [liftRho_add]
    rw [hsum_map]
  set S_6 := sumLeaves true (RetainedOracle.queryProgramLaw (simO hN (c_5.unitary O) (O 4))
    (fun _ => 0) P_6 ρ_6)
  change traceRight ((sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0) P_1 (liftRho ρ_6))).submatrix
      (finalLayout layout_6).symm (finalLayout layout_6).symm) =
    projInr (e_sys N) (traceRight (S_6.submatrix layout_6.symm layout_6.symm))
  rw [hsum_true]
  let fwEquiv : (Fin (N + 1) × Fin work_6) × Bool ≃ Fin ((N + 1) * work_6 * 2) :=
    (Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans finProdFinEquiv
  ext i₁ i₂
  simp only [traceRight, Matrix.of_apply, Matrix.submatrix_apply, projInr]
  rw [← Fintype.sum_equiv fwEquiv
      (fun p : (Fin (N + 1) × Fin work_6) × Bool =>
        (postselectProj layout_6 true * liftRho S_6 * (postselectProj layout_6 true)ᴴ)
          ((finalLayout layout_6).symm (i₁, fwEquiv p))
          ((finalLayout layout_6).symm (i₂, fwEquiv p)))
      (fun wfull : Fin ((N + 1) * work_6 * 2) =>
        (postselectProj layout_6 true * liftRho S_6 * (postselectProj layout_6 true)ᴴ)
          ((finalLayout layout_6).symm (i₁, wfull))
          ((finalLayout layout_6).symm (i₂, wfull)))
      (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hdiag_mul : ∀ x y : Fin (I_6 * 2),
      (postselectProj layout_6 true * liftRho S_6 * (postselectProj layout_6 true)ᴴ) x y =
      if (e_sys N (layout_6 (eIOf I_6 x).1).1).isRight = true ∧
          (e_sys N (layout_6 (eIOf I_6 y).1).1).isRight = true ∧
          (eIOf I_6 x).2 = false ∧ (eIOf I_6 y).2 = false
      then S_6 (eIOf I_6 x).1 (eIOf I_6 y).1 else 0 := by
    intro x y
    simp only [postselectProj, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      liftRho, Matrix.submatrix_apply, kronecker_apply', pureDensity, Matrix.of_apply,
      ket, PiLp.single_apply]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · by_cases hx : (e_sys N (layout_6 (eIOf I_6 x).1).1).isRight = true <;>
          by_cases hy : (e_sys N (layout_6 (eIOf I_6 y).1).1).isRight = true <;>
          cases hax : (eIOf I_6 x).2 <;> cases hay : (eIOf I_6 y).2 <;>
          simp [hx, hy]
      · intro z _ hzx
        simp [Ne.symm hzx]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro hy; exact False.elim (hy (Finset.mem_univ _))
  have hsymm_eval : ∀ (i : Fin N) (t : Fin (N + 1)) (wh : Fin work_6) (anc : Bool),
      eIOf I_6 ((finalLayout layout_6).symm (i, fwEquiv ((t, wh), anc))) =
        (layout_6.symm ((e_N1N N).symm (t, i), wh), anc) := by
    intro i t wh anc
    have hdivmod : ∀ {m n : ℕ} (a : Fin m) (b : Fin n),
        (finProdFinEquiv (a, b)).divNat = a ∧ (finProdFinEquiv (a, b)).modNat = b := fun a b => by
      simpa [-Equiv.symm_apply_apply] using finProdFinEquiv.symm_apply_apply (a, b)
    simp [finalLayout, fwEquiv, hdivmod]
  have ht_only : ∀ t : Fin (N + 1),
      (∑ wh : Fin work_6, ∑ anc : Bool,
        (postselectProj layout_6 true * liftRho S_6 * (postselectProj layout_6 true)ᴴ)
          ((finalLayout layout_6).symm (i₁, fwEquiv ((t, wh), anc)))
          ((finalLayout layout_6).symm (i₂, fwEquiv ((t, wh), anc)))) =
      if t = ⟨N, by omega⟩ then
        ∑ wh : Fin work_6, S_6 (layout_6.symm ((e_sys N).symm (Sum.inr i₁), wh))
          (layout_6.symm ((e_sys N).symm (Sum.inr i₂), wh))
      else 0 := by
    intro t
    by_cases ht : t = ⟨N, by omega⟩
    · subst ht
      rw [if_pos rfl]
      refine Finset.sum_congr rfl fun wh _ => ?_
      rw [Fintype.sum_bool]
      have htrue : (postselectProj layout_6 true * liftRho S_6 * (postselectProj layout_6 true)ᴴ)
          ((finalLayout layout_6).symm (i₁, fwEquiv ((⟨N, by omega⟩, wh), true)))
          ((finalLayout layout_6).symm (i₂, fwEquiv ((⟨N, by omega⟩, wh), true))) = 0 := by
        rw [hdiag_mul, hsymm_eval, hsymm_eval]
        simp
      have hfalse : (postselectProj layout_6 true * liftRho S_6 * (postselectProj layout_6 true)ᴴ)
          ((finalLayout layout_6).symm (i₁, fwEquiv ((⟨N, by omega⟩, wh), false)))
          ((finalLayout layout_6).symm (i₂, fwEquiv ((⟨N, by omega⟩, wh), false))) =
          S_6 (layout_6.symm ((e_sys N).symm (Sum.inr i₁), wh))
            (layout_6.symm ((e_sys N).symm (Sum.inr i₂), wh)) := by
        rw [hdiag_mul, hsymm_eval, hsymm_eval]
        have he1 : (e_N1N N).symm (⟨N, by omega⟩, i₁) = (e_sys N).symm (Sum.inr i₁) := by
          simp [e_N1N, e_prod]
        have he2 : (e_N1N N).symm (⟨N, by omega⟩, i₂) = (e_sys N).symm (Sum.inr i₂) := by
          simp [e_N1N, e_prod]
        simp [he1, he2]
      rw [htrue, hfalse, zero_add]
    · rw [if_neg ht]
      refine Finset.sum_eq_zero fun wh _ => Finset.sum_eq_zero fun anc _ => ?_
      rw [hdiag_mul, hsymm_eval]
      have hlt : t.val < N := by
        have := t.isLt
        by_contra hge
        apply ht
        exact Fin.ext (by dsimp; omega)
      have hnotright : (e_sys N ((e_N1N N).symm (t, i₁))).isRight = false := by
        simp [e_N1N, e_prod, hlt]
      simp [hnotright]
  simp_rw [ht_only]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

private def liftStart {I_6 : ℕ} (start_6 : EuclideanSpace ℂ (Fin I_6)) :
    EuclideanSpace ℂ (Fin (I_6 * 2)) :=
  WithLp.toLp 2 fun x => if (eIOf I_6 x).2 = false then start_6 (eIOf I_6 x).1 else 0

private lemma liftStart_isState {I_6 : ℕ} {start_6 : EuclideanSpace ℂ (Fin I_6)}
    (hstart : IsState start_6) : IsState (liftStart start_6) := by
  unfold IsState at hstart ⊢
  have hsq : ‖liftStart start_6‖ ^ 2 = ‖start_6‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv (eIOf I_6).symm
        (fun p : Fin I_6 × Bool => ‖liftStart start_6 ((eIOf I_6).symm p)‖ ^ 2)
        (fun x : Fin (I_6 * 2) => ‖liftStart start_6 x‖ ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [liftStart, Equiv.apply_symm_apply, Fintype.sum_bool]
    simp [EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg (liftStart start_6), norm_nonneg start_6]

private lemma pureDensity_liftStart {I_6 : ℕ} (start_6 : EuclideanSpace ℂ (Fin I_6)) :
    pureDensity (liftStart start_6) = liftRho (pureDensity start_6) := by
  ext x y
  simp only [pureDensity, liftStart, Matrix.of_apply, liftRho, Matrix.submatrix_apply,
    kronecker_apply', ket, PiLp.single_apply]
  cases (eIOf I_6 x).2 <;> cases (eIOf I_6 y).2 <;> simp

private def resetInst {I : ℕ} (start : EuclideanSpace ℂ (Fin I)) (hstart : IsState start) :
    CopyMeasurements.QuantumInstrument (Fin I) (Fin 1) where
  multiplicity := fun _ => I
  kraus _ z := Matrix.of fun i j => if j = z then start i else 0
  complete := by
    have hnorm : ∑ i : Fin I, star (start i) * start i = 1 := by
      have hsq : ∑ i : Fin I, ‖start i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq]
        rw [show ‖start‖ = 1 from hstart, one_pow]
      have hre : (∑ i : Fin I, star (start i) * start i) = ∑ i : Fin I, ((‖start i‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hre, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    ext a b
    rw [Fin.sum_univ_one]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simpa using hnorm
      · intro z _ hz
        simp [Ne.symm hz]
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases hza : a = z
      · subst hza; simp [Ne.symm hab]
      · simp [hza]

private lemma instrumentBranch_resetInst {I : ℕ} (start : EuclideanSpace ℂ (Fin I))
    (hstart : IsState start) (ρ : Matrix (Fin I) (Fin I) ℂ) :
    CopyMeasurements.instrumentBranch (resetInst start hstart) 0 ρ =
      ρ.trace • pureDensity start := by
  ext i j
  dsimp only [CopyMeasurements.instrumentBranch, krausApply, resetInst]
  change (∑ z : Fin I,
      Matrix.of (fun a b => if b = z then start a else 0) * ρ *
      (Matrix.of (fun a b => if b = z then start a else 0))ᴴ) i j =
    (ρ.trace • pureDensity start) i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, pureDensity]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single z]
    · simp [mul_assoc, mul_left_comm]
    · intro x _ hx; simp [hx]
    · intro hz; exact False.elim (hz (Finset.mem_univ _))
  · intro y _ hy; simp [hy]
  · intro hz; exact False.elim (hz (Finset.mem_univ _))

private def replaceHaltFalse {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (rInst : CopyMeasurements.QuantumInstrument I (Fin 1))
    (nextFail : RetainedOracle.QueryProgram J ctl I) :
    RetainedOracle.QueryProgram J ctl I → RetainedOracle.QueryProgram J ctl I
  | .halt true => .halt true
  | .halt false => .instrument 1 rInst (fun _ => nextFail)
  | .apply step next => .apply step (replaceHaltFalse rInst nextFail next)
  | .instrument outcomes M next =>
      .instrument outcomes M fun o => replaceHaltFalse rInst nextFail (next o)

private def iterReset {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (P_1 : RetainedOracle.QueryProgram J ctl I)
    (rInst : CopyMeasurements.QuantumInstrument I (Fin 1)) :
    ℕ → RetainedOracle.QueryProgram J ctl I
  | 0 => .halt false
  | m + 1 => replaceHaltFalse rInst (iterReset P_1 rInst m) P_1

private lemma sumLeaves_replaceHaltFalse {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : ℕ}
    (start : EuclideanSpace ℂ (Fin I)) (hstart : IsState start)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    (nextFail P_base : RetainedOracle.QueryProgram J ctl (Fin I))
    (ρ : Matrix (Fin I) (Fin I) ℂ) :
    sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0)
        (replaceHaltFalse (resetInst start hstart) nextFail P_base) ρ) =
      sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0) P_base ρ) +
        (sumLeaves false (RetainedOracle.queryProgramLaw O (fun _ => 0) P_base ρ)).trace •
          sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0) nextFail (pureDensity start)) := by
  induction P_base generalizing ρ with
  | halt b =>
      cases b
      · simp only [replaceHaltFalse, RetainedOracle.queryProgramLaw]
        rw [show List.finRange 1 = [0] from rfl, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, instrumentBranch_resetInst, queryProgramLaw_smul, sumLeaves_smul]
        simp [sumLeaves]
      · simp [replaceHaltFalse, RetainedOracle.queryProgramLaw, sumLeaves]
  | apply step next ih =>
      simp only [replaceHaltFalse, RetainedOracle.queryProgramLaw]
      have hmap : ∀ (b : Bool) (l : List (RetainedOracle.QueryLeaf (Fin I))) (c : ℕ),
          sumLeaves b (l.map fun leaf => (leaf.1, leaf.2 + c)) = sumLeaves b l := by
        intro b l c
        induction l with
        | nil => rfl
        | cons x xs ihx =>
            dsimp only [sumLeaves] at ihx ⊢
            simp only [List.map_cons, List.sum_cons, ihx]
      rw [hmap, hmap, hmap, ih]
  | instrument outcomes M next ih =>
      simp only [replaceHaltFalse, RetainedOracle.queryProgramLaw]
      rw [sumLeaves_flatMap, sumLeaves_flatMap, sumLeaves_flatMap]
      have hcongr : ((List.finRange outcomes).map fun o =>
          sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0)
            (replaceHaltFalse (resetInst start hstart) nextFail (next o))
            (CopyMeasurements.instrumentBranch M o ρ))) =
          ((List.finRange outcomes).map fun o =>
            sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0) (next o)
              (CopyMeasurements.instrumentBranch M o ρ)) +
            (sumLeaves false (RetainedOracle.queryProgramLaw O (fun _ => 0) (next o)
              (CopyMeasurements.instrumentBranch M o ρ))).trace •
              sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0) nextFail
                (pureDensity start))) :=
        List.map_congr_left fun o _ => ih o (CopyMeasurements.instrumentBranch M o ρ)
      rw [hcongr, sum_map_finRange, sum_map_finRange, sum_map_finRange, Finset.sum_add_distrib,
        Matrix.trace_sum, Finset.sum_smul]

private lemma traceRight_submatrix_add {I : Type*} [Fintype I] [DecidableEq I] {N w : ℕ}
    (layout : I ≃ Fin N × Fin w) (A B : Matrix I I ℂ) :
    traceRight ((A + B).submatrix layout.symm layout.symm) =
      traceRight (A.submatrix layout.symm layout.symm) +
        traceRight (B.submatrix layout.symm layout.symm) := by
  ext i j
  simp [traceRight, Finset.sum_add_distrib]

private lemma traceRight_submatrix_smul {I : Type*} [Fintype I] [DecidableEq I] {N w : ℕ}
    (layout : I ≃ Fin N × Fin w) (c : ℂ) (A : Matrix I I ℂ) :
    traceRight ((c • A).submatrix layout.symm layout.symm) =
      c • traceRight (A.submatrix layout.symm layout.symm) := by
  ext i j
  simp [traceRight, Finset.mul_sum]

private lemma retainedOutput_iterReset_true {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I N work : ℕ}
    (layout : Fin I ≃ Fin N × Fin work)
    (start : EuclideanSpace ℂ (Fin I)) (hstart : IsState start)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (hO : ∀ k, O k ∈ Matrix.unitaryGroup (J k) ℂ)
    (P_1 : RetainedOracle.QueryProgram J ctl (Fin I)) (m : ℕ) :
    let S_1 := RetainedOracle.retainedOutput layout P_1 O (pureDensity start) true
    let p_1 := S_1.trace.re
    RetainedOracle.retainedOutput layout (iterReset P_1 (resetInst start hstart) m) O
        (pureDensity start) true =
      ((∑ k ∈ Finset.range m, (1 - p_1) ^ k : ℝ) : ℂ) • S_1 := by
  intro S_1 p_1
  have hfail_tr :
      (sumLeaves false (RetainedOracle.queryProgramLaw O (fun _ => 0) P_1 (pureDensity start))).trace =
        ((1 - p_1 : ℝ) : ℂ) := by
    have hF_psd : (RetainedOracle.retainedOutput layout P_1 O (pureDensity start) false).PosSemidef :=
      retainedOutput_posSemidef layout P_1 O (pureDensity_posSemidef start) false
    have hF_eq : (sumLeaves false (RetainedOracle.queryProgramLaw O (fun _ => 0) P_1
        (pureDensity start))).trace =
        (RetainedOracle.retainedOutput layout P_1 O (pureDensity start) false).trace := by
      unfold RetainedOracle.retainedOutput
      rw [traceRight_submatrix_trace]
      rfl
    have htr1 : (pureDensity start).trace.re = 1 := by
      have hsq : ∑ i : Fin I, ‖start i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, show ‖start‖ = 1 from hstart, one_pow]
      have hre : (pureDensity start).trace.re = ∑ i : Fin I, ‖start i‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmul : start i * starRingEnd ℂ (start i) = ((‖start i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]
        rw [hmul, Complex.ofReal_re]
      rw [hre, hsq]
    have hadd := retainedOutput_trace_add layout P_1 O hO (pureDensity start)
    rw [htr1] at hadd
    have hF_re : (RetainedOracle.retainedOutput layout P_1 O (pureDensity start) false).trace.re = 1 - p_1 := by
      linarith
    have hF_im : (RetainedOracle.retainedOutput layout P_1 O (pureDensity start) false).trace.im = 0 :=
      (Complex.nonneg_iff.mp hF_psd.trace_nonneg).2.symm
    rw [hF_eq]
    exact Complex.ext hF_re hF_im
  induction m with
  | zero =>
      ext
      simp [iterReset, RetainedOracle.retainedOutput, RetainedOracle.queryProgramLaw, traceRight]
  | succ m ih =>
      unfold iterReset
      have hmain := sumLeaves_replaceHaltFalse start hstart O (iterReset P_1 (resetInst start hstart) m)
        P_1 (pureDensity start)
      have hret : RetainedOracle.retainedOutput layout
          (replaceHaltFalse (resetInst start hstart) (iterReset P_1 (resetInst start hstart) m) P_1)
          O (pureDensity start) true =
          S_1 + ((1 - p_1 : ℝ) : ℂ) •
            RetainedOracle.retainedOutput layout (iterReset P_1 (resetInst start hstart) m) O
              (pureDensity start) true := by
        unfold RetainedOracle.retainedOutput
        change traceRight ((sumLeaves true (RetainedOracle.queryProgramLaw O (fun _ => 0)
            (replaceHaltFalse (resetInst start hstart) (iterReset P_1 (resetInst start hstart) m) P_1)
            (pureDensity start))).submatrix layout.symm layout.symm) = _
        rw [hmain, hfail_tr, traceRight_submatrix_add, traceRight_submatrix_smul]
        rfl
      rw [hret, ih, smul_smul, ← Complex.ofReal_mul]
      conv_lhs => lhs; rw [← one_smul ℂ S_1, ← Complex.ofReal_one]
      rw [← add_smul, ← Complex.ofReal_add]
      congr 2
      rw [Finset.sum_range_succ']
      simp [Finset.mul_sum, pow_succ', add_comm]

private lemma worstCaseQueries_replaceHaltFalse_le_aux {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : ℕ}
    (start : EuclideanSpace ℂ (Fin I)) (hstart : IsState start)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (nextFail P_base : RetainedOracle.QueryProgram J ctl (Fin I))
    {ρ : Matrix (Fin I) (Fin I) ℂ} (hρ : ρ.PosSemidef) (k B_base B_next : ℕ)
    (hB_base : ∀ leaf ∈ RetainedOracle.queryProgramLaw O weight P_base ρ,
      0 < leaf.1.2.trace.re → leaf.2 + k ≤ B_base)
    (hB_next : ∀ leaf ∈ RetainedOracle.queryProgramLaw O weight nextFail (pureDensity start),
      0 < leaf.1.2.trace.re → leaf.2 ≤ B_next) :
    ∀ leaf ∈ RetainedOracle.queryProgramLaw O weight
        (replaceHaltFalse (resetInst start hstart) nextFail P_base) ρ,
      0 < leaf.1.2.trace.re → leaf.2 + k ≤ B_base + B_next := by
  induction P_base generalizing ρ k with
  | halt b =>
      cases b
      · intro leaf hmem hpos
        simp only [replaceHaltFalse, RetainedOracle.queryProgramLaw, List.mem_flatMap,
          List.mem_finRange, true_and] at hmem
        rcases hmem with ⟨o, ho⟩
        have ho0 : o = 0 := Subsingleton.elim o 0
        subst ho0
        simp only [instrumentBranch_resetInst, queryProgramLaw_smul, List.mem_map] at ho
        rcases ho with ⟨leaf', hleaf', rfl⟩
        have hleaf'_psd : leaf'.1.2.PosSemidef :=
          queryProgramLaw_posSemidef O weight nextFail (pureDensity_posSemidef start) leaf' hleaf'
        have hρ_re : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
        have hρ_im : ρ.trace.im = 0 := (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm
        have hl'_re : 0 ≤ leaf'.1.2.trace.re := (Complex.nonneg_iff.mp hleaf'_psd.trace_nonneg).1
        have hl'_im : leaf'.1.2.trace.im = 0 := (Complex.nonneg_iff.mp hleaf'_psd.trace_nonneg).2.symm
        have htr_mul : (ρ.trace • leaf'.1.2).trace.re = ρ.trace.re * leaf'.1.2.trace.re := by
          rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, hρ_im, hl'_im, zero_mul, sub_zero]
        dsimp only at hpos
        rw [htr_mul] at hpos
        have hpos_ρ : 0 < ρ.trace.re := by
          by_contra hle
          have h0 : ρ.trace.re = 0 := le_antisymm (not_lt.mp hle) hρ_re
          rw [h0, zero_mul] at hpos
          exact lt_irrefl 0 hpos
        have hpos_l' : 0 < leaf'.1.2.trace.re := by
          by_contra hle
          have h0 : leaf'.1.2.trace.re = 0 := le_antisymm (not_lt.mp hle) hl'_re
          rw [h0, mul_zero] at hpos
          exact lt_irrefl 0 hpos
        have hk := hB_base ((false, ρ), 0) (by simp [RetainedOracle.queryProgramLaw]) hpos_ρ
        have hn := hB_next leaf' hleaf' hpos_l'
        dsimp at hk ⊢
        omega
      · intro leaf hmem hpos
        have h0 := hB_base leaf hmem hpos
        omega
  | apply step next ih =>
      intro leaf hmem hpos
      simp only [replaceHaltFalse, RetainedOracle.queryProgramLaw, List.mem_map] at hmem
      rcases hmem with ⟨leaf', hleaf', rfl⟩
      let w_s := match step with
        | .known _ => 0
        | .query k _ _ _ => weight k
        | .controlledQuery k _ _ _ _ => weight k
      have hnext := ih (hρ.mul_mul_conjTranspose_same (step.mat O)) (k + w_s) (fun l hl hlpos => by
        have h1 := hB_base (l.1, l.2 + w_s) (by
          simp only [RetainedOracle.queryProgramLaw, List.mem_map]
          refine ⟨l, hl, ?_⟩
          cases step <;> rfl) hlpos
        cases step <;> dsimp only [w_s] at h1 ⊢ <;> omega) leaf' hleaf' hpos
      cases step <;> dsimp only [w_s] at hnext ⊢ <;> omega
  | instrument outcomes M next ih =>
      intro leaf hmem hpos
      simp only [replaceHaltFalse, RetainedOracle.queryProgramLaw, List.mem_flatMap,
        List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨o, ho⟩
      have hbr : (CopyMeasurements.instrumentBranch M o ρ).PosSemidef := by
        simp only [CopyMeasurements.instrumentBranch, krausApply]
        refine Finset.sum_induction _ (fun X : Matrix (Fin I) (Fin I) ℂ => X.PosSemidef)
          (fun _ _ ha hb => ha.add hb)
          Matrix.PosSemidef.zero fun j _ => hρ.mul_mul_conjTranspose_same (M.kraus o j)
      exact ih o hbr k (fun l hl hlpos => hB_base l (by
        simp only [RetainedOracle.queryProgramLaw, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨o, hl⟩) hlpos) leaf ho hpos

private lemma worstCaseQueries_iterReset_le {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : ℕ}
    (start : EuclideanSpace ℂ (Fin I)) (hstart : IsState start)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (P_1 : RetainedOracle.QueryProgram J ctl (Fin I)) (m : ℕ) :
    RetainedOracle.worstCaseQueries (iterReset P_1 (resetInst start hstart) m) O weight
        (pureDensity start) ≤
      m * RetainedOracle.worstCaseQueries P_1 O weight (pureDensity start) := by
  induction m with
  | zero =>
      simp only [iterReset, RetainedOracle.worstCaseQueries, RetainedOracle.queryProgramLaw,
        List.filter_cons, List.filter_nil, Nat.zero_mul, Nat.le_zero]
      split_ifs <;> simp
  | succ m ih =>
      unfold iterReset RetainedOracle.worstCaseQueries
      refine foldl_max_le (fun leaf : RetainedOracle.QueryLeaf (Fin I) => leaf.2) _ 0 _
        (Nat.zero_le _) fun leaf hmem => ?_
      rw [List.mem_filter] at hmem
      rcases hmem with ⟨hmem1, hpos1⟩
      have hB_base : ∀ l ∈ RetainedOracle.queryProgramLaw O weight P_1 (pureDensity start),
          0 < l.1.2.trace.re → l.2 + 0 ≤
            RetainedOracle.worstCaseQueries P_1 O weight (pureDensity start) := fun l hl hlpos => by
        rw [add_zero]
        exact le_foldl_max (fun x : RetainedOracle.QueryLeaf (Fin I) => x.2) _ 0 l
          (List.mem_filter.mpr ⟨hl, decide_eq_true hlpos⟩)
      have hB_next : ∀ l ∈ RetainedOracle.queryProgramLaw O weight
            (iterReset P_1 (resetInst start hstart) m) (pureDensity start),
          0 < l.1.2.trace.re →
            l.2 ≤ m * RetainedOracle.worstCaseQueries P_1 O weight (pureDensity start) :=
        fun l hl hlpos => le_trans
          (le_foldl_max (fun x : RetainedOracle.QueryLeaf (Fin I) => x.2) _ 0 l
            (List.mem_filter.mpr ⟨hl, decide_eq_true hlpos⟩))
          ih
      have hres := worstCaseQueries_replaceHaltFalse_le_aux start hstart O weight
        (iterReset P_1 (resetInst start hstart) m) P_1 (pureDensity_posSemidef start) 0
        (RetainedOracle.worstCaseQueries P_1 O weight (pureDensity start))
        (m * RetainedOracle.worstCaseQueries P_1 O weight (pureDensity start))
        hB_base hB_next leaf hmem1 (of_decide_eq_true hpos1)
      rw [add_zero] at hres
      calc leaf.2 ≤ RetainedOracle.worstCaseQueries P_1 O weight (pureDensity start) +
            m * RetainedOracle.worstCaseQueries P_1 O weight (pureDensity start) := hres
        _ = (m + 1) * RetainedOracle.worstCaseQueries P_1 O weight (pureDensity start) := by
            ring

private lemma six_trials_bound {p : ℝ} (hp_ge : 1 / 8 ≤ p) (hp_le : p ≤ 1) :
    1 / 2 ≤ (∑ k ∈ Finset.range 6, (1 - p) ^ k) * p := by
  have hgeom : (∑ k ∈ Finset.range 6, (1 - p) ^ k) * p = 1 - (1 - p) ^ 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero]
    ring
  rw [hgeom]
  have h1mp_nonneg : 0 ≤ 1 - p := by linarith
  have h1mp_le : 1 - p ≤ 7 / 8 := by linarith
  have hpow : (1 - p) ^ 6 ≤ (7 / 8 : ℝ) ^ 6 := pow_le_pow_left₀ h1mp_nonneg h1mp_le 6
  have hnum : (7 / 8 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
  linarith

/-! ## Section 5: Main Theorem -/

private lemma log_24_div_le {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) :
    Real.log (24 / eps) ≤ 5 * Real.log (2 / eps) := by
  have h2eps : 2 < 2 / eps := (lt_div_iff₀ heps0).mpr (by linarith)
  have hlog2 : Real.log 2 < Real.log (2 / eps) := Real.log_lt_log (by norm_num) h2eps
  have h24 : 24 / eps = 12 * (2 / eps) := by ring
  rw [h24, Real.log_mul (by norm_num) (by positivity)]
  have hlog12 : Real.log 12 ≤ 4 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  linarith

private lemma theorem_4_hermitian_aux :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (kappa eps : ℝ), 1 ≤ d → 1 ≤ kappa → 0 < eps → eps < 1 →
      hermitianQueryComplexity d kappa eps ≤
        ENNReal.ofReal (C * kappa * Real.sqrt d * Real.log (2 / eps)) := by
  obtain ⟨C_5, hthm5⟩ := QAlgorithms.OptimalQLSPPaper.theorem_5
  obtain ⟨C_6, hC6_pos, hthm6⟩ := QAlgorithms.OptimalQLSPPaper.theorem_6
  refine ⟨150 * ((C_5 : ℝ) + 1) * C_6, by positivity, ?_⟩
  intro d kappa eps hd hkappa heps0 heps1
  unfold hermitianQueryComplexity
  refine iSup_le fun N => iSup_le fun hN => iSup_le fun hdN =>
    iSup_le fun b => iSup_le fun w => iSup_le fun decode => ?_
  obtain ⟨a_5, c_5, hc5_queries, hc5_prop⟩ := hthm5 N d b w decode hN hd hdN
  let n_M : ℕ := N * N + N
  have hn_M : 0 < n_M := by dsimp [n_M]; omega
  let kappa_M : ℝ := 5 * kappa * Real.sqrt d
  have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hkappa_M : 1 ≤ kappa_M := by
    dsimp [kappa_M]
    nlinarith
  let eps_M : ℝ := eps / 12
  have heps_M0 : 0 < eps_M := by dsimp [eps_M]; linarith
  have heps_M1 : eps_M < 1 := by dsimp [eps_M]; linarith
  obtain ⟨I_6, work_6, layout_6, start_6, hstart_6, P_6, hP6_prop⟩ :=
    hthm6 n_M a_5 w hn_M kappa_M eps_M hkappa_M heps_M0 heps_M1
  let I : ℕ := I_6 * 2
  let work : ℕ := (N + 1) * work_6 * 2
  let layout : Fin I ≃ Fin N × Fin work := finalLayout layout_6
  let start : EuclideanSpace ℂ (Fin I) := liftStart start_6
  have hstart : IsState start := liftStart_isState hstart_6
  let P_mid := compileProgram hN c_5 P_6
  let P_1 := replaceHaltTrue (postselectInst layout_6) P_mid
  let P := iterReset P_1 (resetInst start hstart) 6
  let R_6 : ℝ := C_6 * kappa_M * Real.log (2 / eps_M)
  let B_6 : ℕ := Nat.floor R_6
  let budget : ℕ := 6 * C_5 * B_6
  have hsolver : IsHermitianSolver hN d kappa eps decode layout start hstart P budget := by
    refine ⟨hd, hdN, hkappa, heps0, heps1, ?_⟩
    intro A hA hAherm hAsp hAnorm hAinv bvec hb O hOacc hOprep
    have hO_unit : ∀ k : Fin 5, O k ∈ Matrix.unitaryGroup (OptimalQLSP.OracleRegisters N b w k) ℂ := by
      intro k
      fin_cases k
      · exact hOacc.2.2.2.1.1
      · exact hOacc.2.2.2.2.1.1
      · exact hOacc.2.2.2.2.2.1.1
      · exact hOacc.2.2.2.2.2.2.1
      · exact hOprep.2.2.1
    obtain ⟨M_blk, hbe_blk, hMblk_norm, hMblk_unit, hMblk_inv, h22, hrec⟩ :=
      hc5_prop A kappa O hA hAherm hAsp hAnorm hAinv hOacc
    let M : Matrix (Fin n_M) (Fin n_M) ℂ := M_blk.submatrix (e_sys N) (e_sys N)
    have hM_unit : IsUnit M := (isUnit_and_inv_submatrix (e_sys N) hMblk_unit).1
    have hM_norm : specNorm M ≤ 1 := by
      rw [show specNorm M = specNorm M_blk from specNorm_submatrix_equiv (e_sys N) M_blk]
      exact hMblk_norm
    have hM_inv : specNorm M⁻¹ ≤ kappa_M := by
      rw [show M⁻¹ = M_blk⁻¹.submatrix (e_sys N) (e_sys N) from
        (isUnit_and_inv_submatrix (e_sys N) hMblk_unit).2, specNorm_submatrix_equiv]
      exact hMblk_inv
    let hb_M : b_M bvec ≠ 0 := b_M_ne_zero hb
    let O_M := simO hN (c_5.unitary O) (O 4)
    have hO_M0 : IsBlockEncoding (zeroAnc a_5) (O_M 0) 1 0 M :=
      simO_isBlockEncoding hbe_blk
    have hO_M1 : LinearSystemAccess.IsWorkspaceStatePrep (b_M bvec) (O_M 1) :=
      simBM_isWorkspaceStatePrep hN hOprep
    have hO_M_unit : ∀ k : Fin 2, O_M k ∈ Matrix.unitaryGroup (BlockQLSPRegs a_5 n_M w k) ℂ := by
      intro k
      fin_cases k
      · exact hO_M0.1
      · exact hO_M1.2.2.1
    obtain ⟨hsol6, hq6⟩ := hP6_prop M hM_unit hM_norm hM_inv (b_M bvec) hb_M O_M hO_M0 hO_M1
    rcases hsol6 with ⟨hS6_psd, hF6_psd, h6_sum, _, hp6_ge, hdist6⟩
    let S_6 := RetainedOracle.retainedOutput layout_6 P_6 O_M (pureDensity start_6) true
    let S_1 := RetainedOracle.retainedOutput layout P_1 O (pureDensity start) true
    let F_1 := RetainedOracle.retainedOutput layout P_1 O (pureDensity start) false
    have hS1_eq : S_1 = projInr (e_sys N) S_6 := by
      dsimp [S_1, start, P_1, P_mid, layout, S_6, O_M]
      rw [pureDensity_liftStart]
      exact retainedOutput_postselect_compile hN c_5 layout_6 P_6 O (pureDensity start_6)
    have hp6_pos : 0 < S_6.trace.re := by
      change 0 < (RetainedOracle.retainedOutput layout_6 P_6 O_M (pureDensity start_6) true).trace.re
      linarith
    have hS6_tr : S_6.trace = (S_6.trace.re : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp hS6_psd.trace_nonneg).2.symm
    let ρ_6 : Matrix (Fin n_M) (Fin n_M) ℂ := (S_6.trace.re : ℂ)⁻¹ • S_6
    have hρ6_psd : ρ_6.PosSemidef :=
      hS6_psd.smul (by rw [← Complex.ofReal_inv]; exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hp6_pos.le, rfl⟩)
    have hρ6_tr : ρ_6.trace = 1 := by
      dsimp [ρ_6]
      rw [Matrix.trace_smul, smul_eq_mul]
      conv_lhs => rhs; rw [hS6_tr]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp6_pos.ne')
    let x_hat_M := linearSystemSolution hn_M M hM_unit (b_M bvec) hb_M
    let x_hat_A := linearSystemSolution hN A hA bvec hb
    have hxM_isState : IsState x_hat_M := by
      dsimp [x_hat_M, linearSystemSolution, normalizedVec, IsState]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (act_inv_ne_zero hM_unit hb_M))
    have hxA_isState : IsState x_hat_A := by
      dsimp [x_hat_A, linearSystemSolution, normalizedVec, IsState]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (act_inv_ne_zero hA hb))
    have hτ_tr : (pureDensity x_hat_M).trace = 1 := by
      have hsq : ∑ i : Fin n_M, ‖x_hat_M i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, show ‖x_hat_M‖ = 1 from hxM_isState, one_pow]
      have hre : (pureDensity x_hat_M).trace = ∑ i : Fin n_M, ((‖x_hat_M i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [hre, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    have hσ_tr : (pureDensity x_hat_A).trace = 1 := by
      have hsq : ∑ i : Fin N, ‖x_hat_A i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, show ‖x_hat_A‖ = 1 from hxA_isState, one_pow]
      have hre : (pureDensity x_hat_A).trace = ∑ i : Fin N, ((‖x_hat_A i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [hre, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    obtain ⟨q_ideal, hq_ideal, hproj_τ⟩ :=
      projInr_pureDensity_solution hN hd A hA M_blk hMblk_unit h22 hrec bvec hb
    have hps_bd := postselect_traceDistance_bound (e_sys N) hρ6_psd hρ6_tr
      (pureDensity_posSemidef x_hat_M) hτ_tr hdist6 hproj_τ (pureDensity_posSemidef x_hat_A)
      hσ_tr hq_ideal heps_M0 (by dsimp [eps_M]; linarith)
    rcases hps_bd with ⟨hq_inr_ge, hdist_inr⟩
    let q_inr := (projInr (e_sys N) ρ_6).trace.re
    have hq_inr_pos : 0 < q_inr := by linarith
    have hS1_norm_eq : (S_1.trace.re : ℂ)⁻¹ • S_1 = (q_inr : ℂ)⁻¹ • projInr (e_sys N) ρ_6 := by
      have hproj_smul : projInr (e_sys N) S_6 = (S_6.trace.re : ℂ) • projInr (e_sys N) ρ_6 := by
        ext i j
        simp only [projInr, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ρ_6]
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp6_pos.ne'), one_mul]
      have htr_S1 : S_1.trace.re = S_6.trace.re * q_inr := by
        rw [hS1_eq, hproj_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [htr_S1, hS1_eq, hproj_smul, smul_smul, Complex.ofReal_mul, mul_inv,
        mul_right_comm (S_6.trace.re : ℂ)⁻¹,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp6_pos.ne'), one_mul]
    have hp1_ge : 1 / 8 ≤ S_1.trace.re := by
      have htr_S1 : S_1.trace.re = S_6.trace.re * q_inr := by
        have hproj_smul : projInr (e_sys N) S_6 = (S_6.trace.re : ℂ) • projInr (e_sys N) ρ_6 := by
          ext i j
          simp only [projInr, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ρ_6]
          rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp6_pos.ne'), one_mul]
        rw [hS1_eq, hproj_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [htr_S1]
      nlinarith [hp6_ge, hq_inr_ge]
    have hS1_psd : S_1.PosSemidef := retainedOutput_posSemidef layout P_1 O (pureDensity_posSemidef start) true
    have hF1_psd : F_1.PosSemidef := retainedOutput_posSemidef layout P_1 O (pureDensity_posSemidef start) false
    have hstart_tr : (pureDensity start).trace.re = 1 := by
      have hsq : ∑ i : Fin I, ‖start i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, show ‖start‖ = 1 from hstart, one_pow]
      have hre : (pureDensity start).trace.re = ∑ i : Fin I, ‖start i‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmul : start i * starRingEnd ℂ (start i) = ((‖start i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]
        rw [hmul, Complex.ofReal_re]
      rw [hre, hsq]
    have hp1_le : S_1.trace.re ≤ 1 := by
      have hadd := retainedOutput_trace_add layout P_1 O hO_unit (pureDensity start)
      rw [hstart_tr] at hadd
      have hF1_nonneg : 0 ≤ F_1.trace.re := (Complex.nonneg_iff.mp hF1_psd.trace_nonneg).1
      linarith
    constructor
    · have hS_psd : (RetainedOracle.retainedOutput layout P O (pureDensity start) true).PosSemidef :=
        retainedOutput_posSemidef layout P O (pureDensity_posSemidef start) true
      have hF_psd : (RetainedOracle.retainedOutput layout P O (pureDensity start) false).PosSemidef :=
        retainedOutput_posSemidef layout P O (pureDensity_posSemidef start) false
      have htr_sum : (RetainedOracle.retainedOutput layout P O (pureDensity start) true).trace.re +
          (RetainedOracle.retainedOutput layout P O (pureDensity start) false).trace.re = 1 := by
        rw [retainedOutput_trace_add layout P O hO_unit (pureDensity start), hstart_tr]
      have hS_eq := retainedOutput_iterReset_true layout start hstart O hO_unit P_1 6
      change RetainedOracle.retainedOutput layout P O (pureDensity start) true =
          ((∑ k ∈ Finset.range 6, (1 - S_1.trace.re) ^ k : ℝ) : ℂ) • S_1 at hS_eq
      let c : ℝ := ∑ k ∈ Finset.range 6, (1 - S_1.trace.re) ^ k
      have hc_ge1 : 1 ≤ c := by
        dsimp [c]
        rw [Finset.sum_range_succ']
        have hsum_nonneg : 0 ≤ ∑ x ∈ Finset.range 5, (1 - S_1.trace.re) ^ (x + 1) :=
          Finset.sum_nonneg fun k _ => pow_nonneg (by linarith) _
        linarith
      have hc_pos : 0 < c := by linarith
      have hStr_eq : (RetainedOracle.retainedOutput layout P O (pureDensity start) true).trace.re =
          c * S_1.trace.re := by
        rw [hS_eq, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      refine ⟨hS_psd, hF_psd, htr_sum, heps0.le, ?_, ?_⟩
      · rw [hStr_eq]
        exact six_trials_bound hp1_ge hp1_le
      · have hnorm_eq :
            ((RetainedOracle.retainedOutput layout P O (pureDensity start) true).trace.re : ℂ)⁻¹ •
              RetainedOracle.retainedOutput layout P O (pureDensity start) true =
            (S_1.trace.re : ℂ)⁻¹ • S_1 := by
          rw [hStr_eq, hS_eq, smul_smul, Complex.ofReal_mul, mul_inv, mul_assoc,
            mul_comm (S_1.trace.re : ℂ)⁻¹, ← mul_assoc,
            show (∑ k ∈ Finset.range 6, (1 - S_1.trace.re) ^ k : ℝ) = c from rfl,
            inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne'), one_mul]
        rw [hnorm_eq, hS1_norm_eq]
        have h6eps : 6 * eps_M ≤ eps := by dsimp [eps_M]; linarith
        exact le_trans hdist_inr h6eps
    · have h1 := worstCaseQueries_iterReset_le start hstart O (fun k => if k = 4 then 0 else 1) P_1 6
      have h2 := worstCaseQueries_replaceHaltTrue_le layout_6 O (fun k => if k = 4 then 0 else 1)
        P_mid (pureDensity_posSemidef start)
      have h3 : RetainedOracle.worstCaseQueries P_mid O (fun k => if k = 4 then 0 else 1)
            (pureDensity start) ≤
          C_5 * RetainedOracle.worstCaseQueries P_6 O_M (fun _ => 1) (pureDensity start_6) := by
        dsimp [P_mid, start, O_M]
        rw [pureDensity_liftStart]
        exact worstCaseQueries_compileProgram_le hN c_5 hc5_queries O P_6 (pureDensity start_6)
      have hq6_nat : RetainedOracle.worstCaseQueries P_6 O_M (fun _ => 1) (pureDensity start_6) ≤ B_6 := by
        dsimp [B_6, R_6]
        have hR6_nonneg : 0 ≤ C_6 * kappa_M * Real.log (2 / eps_M) := by
          have hlog : 0 ≤ Real.log (2 / eps_M) := Real.log_nonneg (by
            rw [le_div_iff₀ heps_M0]; linarith)
          positivity
        exact (Nat.le_floor_iff hR6_nonneg).mpr hq6
      calc RetainedOracle.worstCaseQueries P O (fun k => if k = 4 then 0 else 1) (pureDensity start)
          ≤ 6 * RetainedOracle.worstCaseQueries P_1 O (fun k => if k = 4 then 0 else 1)
              (pureDensity start) := h1
        _ ≤ 6 * RetainedOracle.worstCaseQueries P_mid O (fun k => if k = 4 then 0 else 1)
              (pureDensity start) := Nat.mul_le_mul_left 6 h2
        _ ≤ 6 * (C_5 * RetainedOracle.worstCaseQueries P_6 O_M (fun _ => 1) (pureDensity start_6)) :=
            Nat.mul_le_mul_left 6 h3
        _ ≤ 6 * (C_5 * B_6) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left C_5 hq6_nat)
        _ = budget := by ring
  have hsInf : sInf {q : ℝ≥0∞ | ∃ budget : ℕ, q = budget ∧ ∃ I work : ℕ,
      ∃ layout : Fin I ≃ Fin N × Fin work, ∃ start : EuclideanSpace ℂ (Fin I),
      ∃ normalized : IsState start,
      ∃ P : RetainedOracle.QueryProgram (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin I),
        IsHermitianSolver hN d kappa eps decode layout start normalized P budget} ≤
      (budget : ℝ≥0∞) :=
    sInf_le ⟨budget, rfl, I, work, layout, start, hstart, P, hsolver⟩
  have hbudget_real : (budget : ℝ) ≤ 150 * ((C_5 : ℝ) + 1) * C_6 * kappa * Real.sqrt d * Real.log (2 / eps) := by
    have hB6_le : (B_6 : ℝ) ≤ R_6 := Nat.floor_le (by
      have hlog : 0 ≤ Real.log (2 / eps_M) := Real.log_nonneg (by
        rw [le_div_iff₀ heps_M0]; linarith)
      dsimp [R_6]; positivity)
    have hlog_le : Real.log (2 / eps_M) ≤ 5 * Real.log (2 / eps) := by
      have h2eq : 2 / eps_M = 24 / eps := by dsimp [eps_M]; ring
      rw [h2eq]
      exact log_24_div_le heps0 heps1
    have hlog_nonneg : 0 ≤ Real.log (2 / eps) := Real.log_nonneg (by
      rw [le_div_iff₀ heps0]; linarith)
    calc (budget : ℝ)
        = 6 * (C_5 : ℝ) * (B_6 : ℝ) := by dsimp [budget]; push_cast; ring
      _ ≤ 6 * (C_5 : ℝ) * R_6 :=
          mul_le_mul_of_nonneg_left hB6_le (by positivity)
      _ = 6 * (C_5 : ℝ) * (C_6 * (5 * kappa * Real.sqrt d) * Real.log (2 / eps_M)) := rfl
      _ ≤ 6 * (C_5 : ℝ) * (C_6 * (5 * kappa * Real.sqrt d) * (5 * Real.log (2 / eps))) := by
          gcongr
      _ = 150 * (C_5 : ℝ) * C_6 * kappa * Real.sqrt d * Real.log (2 / eps) := by ring
      _ ≤ 150 * ((C_5 : ℝ) + 1) * C_6 * kappa * Real.sqrt d * Real.log (2 / eps) := by
          have hC5 : (C_5 : ℝ) ≤ (C_5 : ℝ) + 1 := by linarith
          gcongr
  have hbudget_enn : (budget : ℝ≥0∞) = ENNReal.ofReal (budget : ℝ) := by
    simp
  rw [hbudget_enn] at hsInf
  exact le_trans hsInf (ENNReal.ofReal_le_ofReal hbudget_real)

end Theorem4HermitianProof

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

open QAlgorithms QAlgorithms.OptimalQLSPPaper in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (kappa eps : ℝ), 1 ≤ d → 1 ≤ kappa → 0 < eps → eps < 1 →
      hermitianQueryComplexity d kappa eps ≤
        ENNReal.ofReal (C * kappa * Real.sqrt d * Real.log (2 / eps)) :=
  Theorem4HermitianProof.theorem_4_hermitian_aux
