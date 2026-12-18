-- Prove2me | solution 1 for LossyGBS.eq_S19
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:15:51.476792+00:00
-- url     : https://prove2.me/submissions/1173e546-703e-4fdc-beef-dac320cf8530

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair

set_option autoImplicit false

open scoped Matrix
open LossyGBS


open scoped Matrix
open LossyGBS

namespace S13A

variable {M N : ℕ}

lemma isom_re' (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) (j k : Fin N) :
    (∑ l, (V l j).re * (V l k).re) + (∑ l, (V l j).im * (V l k).im) =
      if j = k then 1 else 0 := by
  have h := congrArg Complex.re (congrFun (congrFun hV j) k)
  have hl : ((Vᴴ * V) j k).re =
      (∑ l, (V l j).re * (V l k).re) + (∑ l, (V l j).im * (V l k).im) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hr : ((1 : Matrix (Fin N) (Fin N) ℂ) j k).re = if j = k then 1 else 0 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [← hl, ← hr]; exact h

lemma isom_im' (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) (j k : Fin N) :
    (∑ l, (V l j).re * (V l k).im) - (∑ l, (V l j).im * (V l k).re) = 0 := by
  have h := congrArg Complex.im (congrFun (congrFun hV j) k)
  have hl : ((Vᴴ * V) j k).im =
      (∑ l, (V l j).re * (V l k).im) - (∑ l, (V l j).im * (V l k).re) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.im_sum, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hr : ((1 : Matrix (Fin N) (Fin N) ℂ) j k).im = 0 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [← hl, ← hr]; exact h

lemma OtO (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) :
    (realify V)ᵀ * realify V = 1 := by
  ext a b
  have hre := isom_re' V hV
  have him := isom_im' V hV
  rcases a with j | j <;> rcases b with k | k
  · simp [realify, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    exact hre j k
  · simp [realify, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    linarith [him j k]
  · simp [realify, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    linarith [him j k]
  · simp [realify, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [add_comm]; exact hre j k

lemma P_sq (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) :
    occProj V * occProj V = occProj V := by
  unfold occProj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (realify V)ᵀ, OtO V hV, Matrix.one_mul]

lemma P_transpose (V : Matrix (Fin M) (Fin N) ℂ) : (occProj V)ᵀ = occProj V := by
  unfold occProj; rw [Matrix.transpose_mul, Matrix.transpose_transpose]

lemma modeProj_sum (M : ℕ) : ∑ i : Fin M, modeProj i = (1 : Cov M) := by
  ext a b
  simp only [modeProj, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hab
  · subst hab
    rcases a with y | y
    · rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
  · simp

lemma modeProj_transpose (i : Fin M) : (modeProj i)ᵀ = modeProj i := by
  unfold modeProj; exact Matrix.diagonal_transpose _

lemma modeProj_sq (i : Fin M) : modeProj i * modeProj i = modeProj i := by
  unfold modeProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext a; split_ifs <;> simp

/-- `ℓ_i = Σ_k |V_ik|²`. -/
noncomputable def ell (V : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) : ℝ :=
  ∑ k, ((V i k).re ^ 2 + (V i k).im ^ 2)

lemma ell_nonneg (V : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) : 0 ≤ ell V i :=
  Finset.sum_nonneg fun k _ => by positivity

/-- The two-block diagonal matrix `diag(a I_N, b I_N)`. -/
noncomputable def D2 (N : ℕ) (a b : ℝ) : Cov N := Matrix.diagonal (Sum.elim (fun _ => a) (fun _ => b))

lemma trace_A_D2 (V : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) (a b : ℝ) :
    ((realify V)ᵀ * modeProj i * realify V * D2 N a b).trace = (a + b) * ell V i := by
  simp only [Matrix.trace, Matrix.diag, D2, Matrix.mul_diagonal]
  rw [Fintype.sum_sum_type]
  simp [realify, modeProj, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply, ell]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma trace_Pi_OEOt (V : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) (E : Cov N) :
    (modeProj i * (realify V * E * (realify V)ᵀ)).trace =
      ((realify V)ᵀ * modeProj i * realify V * E).trace := by
  rw [show modeProj i * (realify V * E * (realify V)ᵀ) =
      (modeProj i * realify V * E) * (realify V)ᵀ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma trace_Pi_P (V : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) :
    (modeProj i * occProj V).trace = 2 * ell V i := by
  have h1 : occProj V = realify V * D2 N 1 1 * (realify V)ᵀ := by
    unfold occProj D2
    rw [show (Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) : Quad N → ℝ) = fun _ => 1 by
      funext x; cases x <;> rfl, Matrix.diagonal_one, Matrix.mul_one]
  rw [h1, trace_Pi_OEOt, trace_A_D2]; ring

end S13A


namespace S13B

open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cont_spec (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_real_spectrum (A := A)).continuousOn f

lemma hcfc_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  rw [← hA.cfc_eq, ← hA.cfc_eq, ← hA.cfc_eq, cfc_mul f g A (cont_spec A f) (cont_spec A g)]

lemma hcfc_id {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : hA.cfc (fun x => x) = A := by
  rw [← hA.cfc_eq]; exact cfc_id' ℝ A hA.isSelfAdjoint

lemma hcfc_const {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ) :
    hA.cfc (fun _ => c) = c • (1 : Matrix ι ι ℝ) := by
  rw [← hA.cfc_eq, cfc_const c A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

lemma hcfc_herm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).IsHermitian := by
  rw [← hA.cfc_eq]; exact cfc_predicate f A

lemma hcfc_psd {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ x ∈ spectrum ℝ A, 0 ≤ f x) : (hA.cfc f).PosSemidef := by
  rw [← hA.cfc_eq, ← Matrix.nonneg_iff_posSemidef]; exact cfc_nonneg hf

lemma hcfc_sub {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc (fun x => f x - g x) = hA.cfc f - hA.cfc g := by
  rw [← hA.cfc_eq, ← hA.cfc_eq, ← hA.cfc_eq, cfc_sub f g A (cont_spec A f) (cont_spec A g)]

lemma hcfc_congr {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ)
    (h : ∀ x ∈ spectrum ℝ A, f x = g x) : hA.cfc f = hA.cfc g := by
  rw [← hA.cfc_eq, ← hA.cfc_eq]; exact cfc_congr h

lemma herm_transpose {R : Matrix ι ι ℝ} (hR : R.IsHermitian) : Rᵀ = R := by
  have := hR.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma herm_of_transpose {R : Matrix ι ι ℝ} (hR : Rᵀ = R) : R.IsHermitian := by
  unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hR

lemma symm_dot {R : Matrix ι ι ℝ} (hR : R.IsHermitian) (x y : ι → ℝ) :
    (R *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (R *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, herm_transpose hR]

lemma psd_qf {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  have := hM.dotProduct_mulVec_nonneg x
  simpa using this

lemma pd_qf {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (M *ᵥ x) := by
  have := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hx
  simpa using this

lemma psd_of_qf {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (h : ∀ x, 0 ≤ x ⬝ᵥ (M *ᵥ x)) :
    M.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (herm_of_transpose hM) fun x => by
    simpa using h x

lemma spec_nonneg_of_psd {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ∀ x ∈ spectrum ℝ M, 0 ≤ x := by
  intro x hx
  rw [hM.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  exact hM.eigenvalues_nonneg j

lemma spec_pos_of_pd {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∀ x ∈ spectrum ℝ M, 0 < x := by
  intro x hx
  rw [hM.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  exact hM.eigenvalues_pos j

lemma dot_self_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma eigvec_ne_zero {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (j : ι) :
    (⇑(hM.eigenvectorBasis j) : ι → ℝ) ≠ 0 := by
  intro h
  have hn := (hM.eigenvectorBasis).orthonormal.1 j
  have : hM.eigenvectorBasis j = 0 := by
    ext i; exact congrFun h i
  rw [this, norm_zero] at hn
  exact zero_ne_one hn

/-- Eigenvalues of a symmetric matrix are bounded by its quadratic-form bounds. -/
lemma spec_le_of_qf {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (c : ℝ)
    (h : ∀ x, x ⬝ᵥ (M *ᵥ x) ≤ c * (x ⬝ᵥ x)) : ∀ μ ∈ spectrum ℝ M, μ ≤ c := by
  intro μ hμ
  rw [hM.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨j, rfl⟩ := hμ
  set w : ι → ℝ := ⇑(hM.eigenvectorBasis j)
  have hw : M *ᵥ w = hM.eigenvalues j • w := hM.mulVec_eigenvectorBasis j
  have hww : 0 < w ⬝ᵥ w := by
    rcases (dot_self_nonneg w).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (dotProduct_self_eq_zero.mp h1.symm) (eigvec_ne_zero hM j)
  have := h w
  rw [hw, dotProduct_smul, smul_eq_mul] at this
  nlinarith

/-- Antitonicity of the inverse on positive definite matrices. -/
lemma inv_antitone (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (A - B).PosSemidef) : (B⁻¹ - A⁻¹).PosSemidef := by
  have hAh := hA.1
  have hpos := spec_pos_of_pd hA
  set R := hAh.cfc (fun x => (Real.sqrt x)⁻¹) with hRdef
  set R' := hAh.cfc Real.sqrt with hR'def
  have hRR' : R * R' = 1 := by
    rw [hRdef, hR'def, hcfc_mul]
    refine (hcfc_congr hAh _ (fun _ => 1) fun x hx => ?_).trans
      ((hcfc_const hAh 1).trans (one_smul _ _))
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos x hx)).ne'
  have hR'R : R' * R = 1 := by
    rw [hRdef, hR'def, hcfc_mul]
    refine (hcfc_congr hAh _ (fun _ => 1) fun x hx => ?_).trans
      ((hcfc_const hAh 1).trans (one_smul _ _))
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos x hx)).ne'
  have hR'R' : R' * R' = A := by
    rw [hR'def, hcfc_mul]
    refine (hcfc_congr hAh _ (fun x => x) fun x hx => ?_).trans (hcfc_id hAh)
    exact Real.mul_self_sqrt (hpos x hx).le
  have hRR : R * R = A⁻¹ := by
    have h1 : A * (R * R) = 1 := by
      rw [← hR'R', Matrix.mul_assoc, ← Matrix.mul_assoc R' R R, hR'R, Matrix.one_mul, hR'R]
    exact (Matrix.inv_eq_right_inv h1).symm
  have hRh : R.IsHermitian := hcfc_herm hAh _
  have hR'h : R'.IsHermitian := hcfc_herm hAh _
  have hRt := herm_transpose hRh
  have hR't := herm_transpose hR'h
  set C := R * B * R with hCdef
  have hCpd : C.PosDef := by
    have := hB.conjTranspose_mul_mul_same (B := R) (by
      intro x y hxy
      have : R' *ᵥ (R *ᵥ x) = R' *ᵥ (R *ᵥ y) := by rw [hxy]
      simpa [Matrix.mulVec_mulVec, hR'R] using this)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hRt] at this
  have hCh := hCpd.1
  -- `1 - C ⪰ 0`
  have h1C : (1 - C).PosSemidef := by
    have := hAB.conjTranspose_mul_mul_same R
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hRt, Matrix.mul_sub, Matrix.sub_mul] at this
    have e : R * A * R = 1 := by
      rw [← hR'R', ← Matrix.mul_assoc, hRR', Matrix.one_mul, hR'R]
    rwa [e] at this
  have hspec1 : ∀ μ ∈ spectrum ℝ C, μ ≤ 1 := by
    refine spec_le_of_qf hCh 1 fun x => ?_
    have := psd_qf h1C x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at this
    linarith
  have hspec0 := spec_pos_of_pd hCpd
  -- `C⁻¹ - 1 ⪰ 0`
  have hCinv : C⁻¹ = hCh.cfc (fun x => x⁻¹) := by
    have h1 : C * hCh.cfc (fun x => x⁻¹) = 1 := by
      have h2 := hcfc_mul hCh (fun x => x) (fun x => x⁻¹)
      rw [hcfc_id hCh] at h2
      rw [h2]
      refine (hcfc_congr hCh _ (fun _ => 1) fun x hx => ?_).trans
        ((hcfc_const hCh 1).trans (one_smul _ _))
      exact mul_inv_cancel₀ (hspec0 x hx).ne'
    exact Matrix.inv_eq_right_inv h1
  have hC1 : (C⁻¹ - 1).PosSemidef := by
    rw [hCinv]
    have e : hCh.cfc (fun x => x⁻¹) - 1 = hCh.cfc (fun x => x⁻¹ - 1) := by
      rw [hcfc_sub hCh (fun x => x⁻¹) (fun _ => 1), hcfc_const, one_smul]
    rw [e]
    refine hcfc_psd hCh _ fun x hx => ?_
    have h0 := hspec0 x hx
    have h1 := hspec1 x hx
    rw [sub_nonneg]
    exact one_le_inv₀ h0 |>.mpr h1
  -- `C⁻¹ = R' B⁻¹ R'`
  have hBunit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have hCinv2 : C⁻¹ = R' * B⁻¹ * R' := by
    apply Matrix.inv_eq_right_inv
    rw [hCdef]
    calc R * B * R * (R' * B⁻¹ * R') = R * B * (R * R') * B⁻¹ * R' := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hRR', Matrix.mul_one, Matrix.mul_assoc R B, Matrix.mul_nonsing_inv _ hBunit,
            Matrix.mul_one, hRR']
  rw [hCinv2] at hC1
  have := hC1.conjTranspose_mul_mul_same R
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hRt, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one] at this
  have e1 : R * (R' * B⁻¹ * R') * R = B⁻¹ := by
    rw [show R * (R' * B⁻¹ * R') * R = (R * R') * B⁻¹ * (R' * R) by simp only [Matrix.mul_assoc],
      hRR', hR'R, Matrix.one_mul, Matrix.mul_one]
  rwa [e1, hRR] at this

/-- A PSD matrix with trace at most `c` is below `c • 1`. -/
lemma psd_le_trace (M : Matrix ι ι ℝ) (hM : M.PosSemidef) (c : ℝ) (htr : M.trace ≤ c) :
    (c • (1 : Matrix ι ι ℝ) - M).PosSemidef := by
  have hMh := hM.1
  have hsum : M.trace = ∑ j, hMh.eigenvalues j := by
    rw [hMh.trace_eq_sum_eigenvalues]; simp
  have hle : ∀ j, hMh.eigenvalues j ≤ c := by
    intro j
    have h0 : ∀ k, 0 ≤ hMh.eigenvalues k := fun k => hM.eigenvalues_nonneg k
    have := Finset.single_le_sum (f := fun k => hMh.eigenvalues k) (fun k _ => h0 k)
      (Finset.mem_univ j)
    linarith
  have e : c • (1 : Matrix ι ι ℝ) - M = hMh.cfc (fun x => c - x) := by
    rw [hcfc_sub hMh (fun _ => c) (fun x => x), hcfc_id, hcfc_const]
  rw [e]
  refine hcfc_psd hMh _ fun x hx => ?_
  rw [hMh.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  linarith [hle j]

/-- The trace of a product of PSD matrices is nonnegative. -/
lemma trace_mul_psd_nonneg (A B : Matrix ι ι ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  have hBh := hB.1
  set S := hBh.cfc Real.sqrt
  have hSS : S * S = B := by
    rw [hcfc_mul]
    refine (hcfc_congr hBh _ (fun x => x) fun x hx => ?_).trans (hcfc_id hBh)
    exact Real.mul_self_sqrt (spec_nonneg_of_psd hB x hx)
  have hSt : Sᵀ = S := herm_transpose (hcfc_herm hBh _)
  have h := hA.conjTranspose_mul_mul_same S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSt] at h
  rw [← hSS, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  -- trace of a PSD matrix is nonnegative
  rw [h.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  exact Finset.sum_nonneg fun j _ => h.eigenvalues_nonneg j

end S13B


namespace S13C

open S13A S13B

variable {M N : ℕ}

section
variable (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V)
include hV

lemma OEO_mul (E F : Cov N) :
    (realify V * E * (realify V)ᵀ) * (realify V * F * (realify V)ᵀ) =
      realify V * (E * F) * (realify V)ᵀ := by
  calc (realify V * E * (realify V)ᵀ) * (realify V * F * (realify V)ᵀ)
      = realify V * E * ((realify V)ᵀ * realify V) * F * (realify V)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [OtO V hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma OEO_mul_compl (E : Cov N) :
    (realify V * E * (realify V)ᵀ) * (1 - occProj V) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, occProj]
  rw [show realify V * E * (realify V)ᵀ * (realify V * (realify V)ᵀ) =
    realify V * E * ((realify V)ᵀ * realify V) * (realify V)ᵀ by simp only [Matrix.mul_assoc],
    OtO V hV, Matrix.mul_one, sub_self]

lemma compl_mul_OEO (E : Cov N) :
    (1 - occProj V) * (realify V * E * (realify V)ᵀ) = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, occProj]
  rw [show realify V * (realify V)ᵀ * (realify V * E * (realify V)ᵀ) =
    realify V * ((realify V)ᵀ * realify V) * E * (realify V)ᵀ by simp only [Matrix.mul_assoc],
    OtO V hV, Matrix.mul_one, sub_self]

lemma compl_sq : (1 - occProj V) * (1 - occProj V) = 1 - occProj V := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, P_sq V hV]; abel

lemma P_eq_OEO : occProj V = realify V * (1 : Cov N) * (realify V)ᵀ := by
  rw [occProj, Matrix.mul_one]

lemma inv_OEO_compl (E Einv : Cov N) (hE : E * Einv = 1) :
    (realify V * E * (realify V)ᵀ + (1 - occProj V))⁻¹ =
      realify V * Einv * (realify V)ᵀ + (1 - occProj V) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, OEO_mul V hV, hE, OEO_mul_compl V hV,
    compl_mul_OEO V hV, compl_sq V hV, ← P_eq_OEO V hV]
  abel

lemma one_add_OEO (c : ℝ) (D : Cov N) :
    (1 : Cov M) + c • (realify V * D * (realify V)ᵀ) =
      realify V * (1 + c • D) * (realify V)ᵀ + (1 - occProj V) := by
  rw [Matrix.mul_add, Matrix.add_mul, ← P_eq_OEO V hV, Matrix.mul_smul, Matrix.smul_mul]
  abel

lemma flow_OEO (τ : ℝ) (D Dinv : Cov N)
    (hD : (1 + (1 - Real.exp (-τ)) • D) * Dinv = 1) :
    flow τ (realify V * D * (realify V)ᵀ) =
      realify V * (Real.exp (-τ) • (D * Dinv)) * (realify V)ᵀ := by
  unfold flow
  rw [one_add_OEO V hV, inv_OEO_compl V hV _ _ hD, Matrix.mul_add, OEO_mul V hV,
    OEO_mul_compl V hV, add_zero, Matrix.mul_smul, Matrix.smul_mul]

lemma OEO_psd (E : Cov N) (hE : E.PosSemidef) : (realify V * E * (realify V)ᵀ).PosSemidef := by
  have := hE.mul_mul_conjTranspose_same (realify V)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

end

lemma D2_mul (a b a' b' : ℝ) : D2 N a b * D2 N a' b' = D2 N (a * a') (b * b') := by
  unfold D2; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext x; cases x <;> rfl

lemma D2_add (a b a' b' : ℝ) : D2 N a b + D2 N a' b' = D2 N (a + a') (b + b') := by
  unfold D2; rw [Matrix.diagonal_add]; congr 1; funext x; cases x <;> rfl

lemma D2_smul (c a b : ℝ) : c • D2 N a b = D2 N (c * a) (c * b) := by
  unfold D2; rw [← Matrix.diagonal_smul]; congr 1; funext x; cases x <;> rfl

lemma D2_one : D2 N 1 1 = 1 := by
  unfold D2; rw [← Matrix.diagonal_one]; congr 1; funext x; cases x <;> rfl

lemma D2_sub (a b a' b' : ℝ) : D2 N a b - D2 N a' b' = D2 N (a - a') (b - b') := by
  unfold D2; rw [Matrix.diagonal_sub]; congr 1; funext x; cases x <;> rfl

lemma one_add_D2 (c a b : ℝ) : (1 : Cov N) + c • D2 N a b = D2 N (1 + c * a) (1 + c * b) := by
  rw [← D2_one, D2_smul, D2_add]

lemma D2_inv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : D2 N a b * D2 N a⁻¹ b⁻¹ = 1 := by
  rw [D2_mul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, D2_one]

lemma D2_psd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (D2 N a b).PosSemidef := by
  unfold D2
  apply Matrix.PosSemidef.diagonal
  intro x; cases x
  · exact ha
  · exact hb

lemma D2_transpose (a b : ℝ) : (D2 N a b)ᵀ = D2 N a b := by
  unfold D2; exact Matrix.diagonal_transpose _

/-- The scalar no-click flow. -/
noncomputable def Fsc (t x : ℝ) : ℝ := Real.exp (-t) * x / (1 + (1 - Real.exp (-t)) * x)

lemma Fsc_zero (x : ℝ) : Fsc 0 x = x := by simp [Fsc]

lemma Fsc_comp (t τ x : ℝ) (h1 : 1 + (1 - Real.exp (-t)) * x ≠ 0)
    (h2 : 1 + (1 - Real.exp (-(t + τ))) * x ≠ 0) :
    Fsc τ (Fsc t x) = Fsc (t + τ) x := by
  unfold Fsc
  have e : Real.exp (-(t + τ)) = Real.exp (-t) * Real.exp (-τ) := by
    rw [← Real.exp_add]; ring_nf
  rw [e] at h2 ⊢
  set a := Real.exp (-t)
  set b := Real.exp (-τ)
  have h3 : 1 + (1 - b) * (a * x / (1 + (1 - a) * x)) =
      (1 + (1 - a * b) * x) / (1 + (1 - a) * x) := by
    rw [eq_div_iff h1, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring
  rw [h3, mul_div_assoc', div_div_div_cancel_right₀ h1]
  ring

lemma flow_D2 (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) (τ a b : ℝ)
    (ha : 1 + (1 - Real.exp (-τ)) * a ≠ 0) (hb : 1 + (1 - Real.exp (-τ)) * b ≠ 0) :
    flow τ (realify V * D2 N a b * (realify V)ᵀ) =
      realify V * D2 N (Fsc τ a) (Fsc τ b) * (realify V)ᵀ := by
  rw [flow_OEO V hV τ (D2 N a b) (D2 N (1 + (1 - Real.exp (-τ)) * a)⁻¹
    (1 + (1 - Real.exp (-τ)) * b)⁻¹) (by rw [one_add_D2]; exact D2_inv _ _ ha hb)]
  rw [D2_mul, D2_smul]
  unfold Fsc
  congr 3 <;> field_simp

end S13C


namespace S13D

open S13A S13B S13C

lemma n0_pos (r : ℝ) (hr : 0 < r) : 0 < n0 r := by
  unfold n0; have := Real.sinh_pos_iff.mpr hr; positivity

lemma pr_dr (r : ℝ) : pr r * dr r = n0 r := by
  unfold pr dr n0 m0
  have := Real.cosh_sq_sub_sinh_sq r
  nlinarith [this]

lemma dr_eq (r : ℝ) : dr r = (1 - Real.exp (-r) ^ 2) / 2 := by
  unfold dr m0 n0
  have h1 : Real.sinh r * Real.cosh r - Real.sinh r ^ 2 =
      Real.sinh r * (Real.cosh r - Real.sinh r) := by ring
  rw [h1, Real.cosh_sub_sinh, Real.sinh_eq]
  have : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [this]

lemma dr_pos (r : ℝ) (hr : 0 < r) : 0 < dr r := by
  rw [dr_eq]
  have h1 : Real.exp (-r) < 1 := by
    have := Real.exp_lt_exp.mpr (show -r < 0 by linarith); rwa [Real.exp_zero] at this
  have h0 : 0 < Real.exp (-r) := Real.exp_pos _
  nlinarith

lemma dr_lt_half (r : ℝ) : dr r < 1 / 2 := by
  rw [dr_eq]; have := Real.exp_pos (-r); nlinarith

lemma pr_pos (r : ℝ) (hr : 0 < r) : 0 < pr r := by
  have h := pr_dr r
  have := n0_pos r hr
  have := dr_pos r hr
  by_contra hc; push Not at hc
  nlinarith

lemma inv_dr_sub_inv_pr (r : ℝ) (hr : 0 < r) : 1 / dr r - 1 / pr r = 2 := by
  have hp := pr_pos r hr
  have hd := dr_pos r hr
  have h1 := pr_dr r
  have h2 : pr r - dr r = 2 * n0 r := by unfold pr dr; ring
  rw [div_sub_div _ _ hd.ne' hp.ne', mul_comm (dr r) (pr r), h1]
  rw [show 1 * pr r - dr r * 1 = pr r - dr r by ring, h2]
  field_simp [(n0_pos r hr).ne']

/-- The scalar facts about the diagonal base trajectory. -/
lemma key_scalar (r η t : ℝ) (hr : 0 < r) (hη0 : 0 < η) (hη1 : η < 1) (ht : 0 ≤ t) :
    0 < Fsc t (η * pr r) ∧ 0 < -Fsc t (-(η * dr r)) ∧
    -Fsc t (-(η * dr r)) < 1 ∧
    2 * (-Fsc t (-(η * dr r))) < shiftB η * Real.exp (-t) ∧
    2 * Fsc t (η * pr r) * (-Fsc t (-(η * dr r))) ≤
      shiftB η * Real.exp (-t) * (Fsc t (η * pr r) - (-Fsc t (-(η * dr r)))) ∧
    0 < 1 + (1 - Real.exp (-t)) * (η * pr r) ∧ 0 < 1 + (1 - Real.exp (-t)) * (-(η * dr r)) := by
  have hp := pr_pos r hr
  have hd := dr_pos r hr
  have hd2 := dr_lt_half r
  have hid := inv_dr_sub_inv_pr r hr
  set v := Real.exp (-t) with hv
  have hv0 : 0 < v := Real.exp_pos _
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hA : 0 < 1 + (1 - v) * (η * pr r) := by
    have : 0 ≤ (1 - v) * (η * pr r) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hB : 0 < 1 + (1 - v) * (-(η * dr r)) := by
    have : (1 - v) * (η * dr r) ≤ 1 * (1 / 2) := by
      apply mul_le_mul (by linarith) _ (by positivity) zero_le_one
      nlinarith
    nlinarith
  set β₁ := Fsc t (η * pr r) with hβ₁
  set β₂ := -Fsc t (-(η * dr r)) with hβ₂
  have eβ₁ : β₁ = v * (η * pr r) / (1 + (1 - v) * (η * pr r)) := rfl
  have eβ₂ : β₂ = v * (η * dr r) / (1 + (1 - v) * (-(η * dr r))) := by
    rw [hβ₂, Fsc]; ring
  have hb1 : 0 < β₁ := by rw [eβ₁]; positivity
  have hb2 : 0 < β₂ := by rw [eβ₂]; positivity
  have hb21 : β₂ < 1 := by
    rw [eβ₂, div_lt_one hB]
    have : v * (η * dr r) ≤ 1 * (η * dr r) := mul_le_mul_of_nonneg_right hv1 (by positivity)
    nlinarith
  -- reciprocal identities
  have r1 : 1 / β₁ = 1 / (v * η) * (1 / pr r) + (1 - v) / v := by
    rw [eβ₁]; field_simp
  have r2 : 1 / β₂ = 1 / (v * η) * (1 / dr r) - (1 - v) / v := by
    rw [eβ₂]; field_simp; ring
  set s := shiftB η * v with hs
  have hs0 : 0 < s := by rw [hs, shiftB]; exact mul_pos (div_pos hη0 (by linarith)) hv0
  have r3 : 2 / s = 2 / (v * η) - 2 / v := by
    rw [hs, shiftB]; field_simp [(show (1 : ℝ) - η ≠ 0 by linarith)]
  have hkey : 1 / β₂ - 1 / β₁ = 2 / s + 2 := by
    rw [r1, r2, r3]
    have : 1 / (v * η) * (1 / dr r) - 1 / (v * η) * (1 / pr r) = 2 / (v * η) := by
      rw [← mul_sub, hid]; ring
    field_simp at this ⊢
    nlinarith [this]
  have hmain : 2 / s ≤ 1 / β₂ - 1 / β₁ := by linarith
  refine ⟨hb1, hb2, hb21, ?_, ?_, hA, hB⟩
  · have : 2 / s < 1 / β₂ := by
      have : 0 < 1 / β₁ := by positivity
      linarith
    rw [div_lt_div_iff₀ hs0 hb2] at this
    linarith
  · rw [div_sub_div _ _ hb2.ne' hb1.ne', div_le_div_iff₀ hs0 (by positivity)] at hmain
    nlinarith

end S13D


namespace S13E

open S13A S13B S13C S13D

variable {M N : ℕ}

/-- The base trajectory `F_t(K₀)`. -/
noncomputable def Kb (r η : ℝ) (V : Matrix (Fin M) (Fin N) ℂ) (t : ℝ) : Cov M :=
  realify V * D2 N (Fsc t (η * pr r)) (Fsc t (-(η * dr r))) * (realify V)ᵀ

lemma initialCov_eq (r η : ℝ) (V : Matrix (Fin M) (Fin N) ℂ) :
    initialCov r η V = Kb r η V 0 := by
  unfold initialCov Kb
  rw [Fsc_zero, Fsc_zero, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  unfold squeezeDiag D2
  rw [← Matrix.diagonal_smul]
  congr 1; funext x; cases x <;> simp

lemma OEO_transpose (V : Matrix (Fin M) (Fin N) ℂ) (E : Cov N) (hE : Eᵀ = E) :
    (realify V * E * (realify V)ᵀ)ᵀ = realify V * E * (realify V)ᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hE,
    Matrix.mul_assoc]

lemma pd_OEO_compl (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) (e1 e2 : ℝ)
    (h1 : 0 < e1) (h2 : 0 < e2) :
    (realify V * D2 N e1 e2 * (realify V)ᵀ + (1 - occProj V)).PosDef := by
  set G := realify V * D2 N (Real.sqrt e1) (Real.sqrt e2) * (realify V)ᵀ + (1 - occProj V)
  set Gi := realify V * D2 N (Real.sqrt e1)⁻¹ (Real.sqrt e2)⁻¹ * (realify V)ᵀ + (1 - occProj V)
  have hs1 : 0 < Real.sqrt e1 := Real.sqrt_pos.mpr h1
  have hs2 : 0 < Real.sqrt e2 := Real.sqrt_pos.mpr h2
  have hGG : G * G = realify V * D2 N e1 e2 * (realify V)ᵀ + (1 - occProj V) := by
    simp only [G]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, OEO_mul V hV, OEO_mul_compl V hV,
      compl_mul_OEO V hV, compl_sq V hV, D2_mul, Real.mul_self_sqrt h1.le,
      Real.mul_self_sqrt h2.le]
    abel
  have hGiG : Gi * G = 1 := by
    simp only [G, Gi]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, OEO_mul V hV, OEO_mul_compl V hV,
      compl_mul_OEO V hV, compl_sq V hV, D2_mul, inv_mul_cancel₀ hs1.ne', inv_mul_cancel₀ hs2.ne',
      D2_one, ← P_eq_OEO V hV]
    abel
  have hGt : Gᵀ = G := by
    simp only [G]
    rw [Matrix.transpose_add, OEO_transpose V _ (D2_transpose _ _), Matrix.transpose_sub,
      Matrix.transpose_one, P_transpose]
  have hsym : (realify V * D2 N e1 e2 * (realify V)ᵀ + (1 - occProj V))ᵀ =
      realify V * D2 N e1 e2 * (realify V)ᵀ + (1 - occProj V) := by
    rw [Matrix.transpose_add, OEO_transpose V _ (D2_transpose _ _), Matrix.transpose_sub,
      Matrix.transpose_one, P_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (herm_of_transpose hsym) fun x hx => ?_
  simp only [star_trivial]
  rw [← hGG, ← Matrix.mulVec_mulVec, ← symm_dot (herm_of_transpose hGt)]
  have hGx : G *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have : Gi *ᵥ (G *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hGiG, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at this
    exact this.symm
  rcases (dot_self_nonneg (G *ᵥ x)).lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hGx

lemma flow_formula (X : Cov M) (c : ℝ) (hc : c ≠ 0) (hu : IsUnit (1 + c • X).det) :
    X * (1 + c • X)⁻¹ = c⁻¹ • (1 - (1 + c • X)⁻¹) := by
  have h := Matrix.mul_nonsing_inv (1 + c • X) hu
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at h
  have : c • (X * (1 + c • X)⁻¹) = 1 - (1 + c • X)⁻¹ := by
    rw [eq_sub_iff_add_eq, add_comm]; exact h
  rw [← this, smul_smul, inv_mul_cancel₀ hc, one_smul]

lemma inv_comm_of_comm (A P : Cov M) (hAP : A * P = P * A) (hu : IsUnit A.det) :
    A⁻¹ * P = P * A⁻¹ := by
  calc A⁻¹ * P = A⁻¹ * P * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = A⁻¹ * (A * P) * A⁻¹ := by rw [hAP]; simp only [Matrix.mul_assoc]
    _ = P * A⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

lemma modeProj_psd (i : Fin M) : (modeProj i).PosSemidef := by
  unfold modeProj
  apply Matrix.PosSemidef.diagonal
  intro a; simp only [Pi.zero_apply]; split_ifs <;> norm_num

lemma jump_psd (K : Cov M) (hK : Kᵀ = K) (i : Fin M) (hr : 0 ≤ rate K i) :
    (jump K i).PosSemidef := by
  unfold jump
  have h := (modeProj_psd i).conjTranspose_mul_mul_same K
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hK] at h
  exact h.smul (inv_nonneg.mpr hr)

end S13E



namespace S19A

open Filter Topology MeasureTheory Set

variable {ι : Type*} [Fintype ι]

noncomputable def cc (t : ℝ) : ℝ := 1 - Real.exp (-t)
noncomputable def den (μ t : ℝ) : ℝ := 1 + cc t * μ
noncomputable def ff (μ t : ℝ) : ℝ := Real.exp (-t) * μ / den μ t
noncomputable def SS (μ : ι → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(1 / 2) * ∑ j, Real.log (den (μ j) t))
noncomputable def vv (μ : ι → ℝ) (t : ℝ) : ℝ := (∑ j, ff (μ j) t) / 2
noncomputable def qq (μ : ι → ℝ) (t : ℝ) : ℝ := ∑ j, ff (μ j) t ^ 2
noncomputable def Sinf (μ : ι → ℝ) : ℝ := Real.exp (-(1 / 2) * ∑ j, Real.log (1 + μ j))

lemma cc_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ cc t := by
  unfold cc
  have := Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)
  linarith

lemma cc_le_one (t : ℝ) : cc t ≤ 1 := by unfold cc; have := Real.exp_pos (-t); linarith

lemma den_pos (μ t : ℝ) (hμ : -1 < μ) (ht : 0 ≤ t) : 0 < den μ t := by
  unfold den
  have h0 := cc_nonneg t ht
  have h1 := cc_le_one t
  rcases le_or_gt 0 μ with h | h
  · nlinarith
  · nlinarith

lemma den_zero (μ : ℝ) : den μ 0 = 1 := by simp [den, cc]

lemma hasDerivAt_expneg (t : ℝ) : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
  have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  exact h.congr_deriv (by simp)

lemma hasDerivAt_cc (t : ℝ) : HasDerivAt cc (Real.exp (-t)) t := by
  have := (hasDerivAt_expneg t).const_sub (1 : ℝ)
  exact this.congr_deriv (by ring)

lemma hasDerivAt_den (μ t : ℝ) : HasDerivAt (den μ) (Real.exp (-t) * μ) t := by
  unfold den
  have := ((hasDerivAt_cc t).mul_const μ).const_add 1
  exact this

lemma hasDerivAt_ff (μ t : ℝ) (hd : den μ t ≠ 0) :
    HasDerivAt (ff μ) (-(ff μ t) - ff μ t ^ 2) t := by
  have h1 : HasDerivAt (fun t => Real.exp (-t) * μ) (-(Real.exp (-t)) * μ) t :=
    (hasDerivAt_expneg t).mul_const μ
  have h2 := h1.div (hasDerivAt_den μ t) hd
  exact h2.congr_deriv (by unfold ff; field_simp; try ring)

lemma hasDerivAt_SS (μ : ι → ℝ) (t : ℝ) (hd : ∀ j, 0 < den (μ j) t) :
    HasDerivAt (SS μ) (-(SS μ t) * vv μ t) t := by
  have hlog : ∀ j ∈ (Finset.univ : Finset ι), HasDerivAt (fun t => Real.log (den (μ j) t))
      (Real.exp (-t) * μ j / den (μ j) t) t := fun j _ =>
    (hasDerivAt_den (μ j) t).log (hd j).ne'
  have hsum := HasDerivAt.fun_sum hlog
  have := (hsum.const_mul (-(1 / 2))).exp
  refine this.congr_deriv ?_
  unfold SS vv ff
  ring

lemma hasDerivAt_vv (μ : ι → ℝ) (t : ℝ) (hd : ∀ j, den (μ j) t ≠ 0) :
    HasDerivAt (vv μ) (-(vv μ t) - qq μ t / 2) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hasDerivAt_ff (μ j) t (hd j))
  have := hsum.div_const 2
  refine this.congr_deriv ?_
  unfold vv qq
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

lemma SS_zero (μ : ι → ℝ) : SS μ 0 = 1 := by simp [SS, den_zero]

lemma SS_pos (μ : ι → ℝ) (t : ℝ) : 0 < SS μ t := Real.exp_pos _

lemma qq_nonneg (μ : ι → ℝ) (t : ℝ) : 0 ≤ qq μ t :=
  Finset.sum_nonneg fun j _ => sq_nonneg _

lemma tendsto_cc : Tendsto cc atTop (𝓝 1) := by
  unfold cc
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  simpa using this

lemma tendsto_den (μ : ℝ) : Tendsto (den μ) atTop (𝓝 (1 + μ)) := by
  unfold den
  have := (tendsto_cc.mul_const μ).const_add 1
  simpa using this

lemma tendsto_ff (μ : ℝ) (hμ : -1 < μ) : Tendsto (ff μ) atTop (𝓝 0) := by
  unfold ff
  have h1 : Tendsto (fun t : ℝ => Real.exp (-t) * μ) atTop (𝓝 (0 * μ)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.mul_const μ
  have := h1.div (tendsto_den μ) (by linarith)
  rw [zero_mul, zero_div] at this
  exact this

lemma tendsto_SS (μ : ι → ℝ) (hμ : ∀ j, -1 < μ j) : Tendsto (SS μ) atTop (𝓝 (Sinf μ)) := by
  unfold SS Sinf
  apply (Real.continuous_exp.tendsto _).comp
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro j _
  exact (tendsto_den (μ j)).log (by linarith [hμ j])

lemma tendsto_vv (μ : ι → ℝ) (hμ : ∀ j, -1 < μ j) : Tendsto (vv μ) atTop (𝓝 0) := by
  unfold vv
  have := (tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => tendsto_ff (μ j) (hμ j)).div_const 2
  simpa using this

lemma tendsto_SSvv (μ : ι → ℝ) (hμ : ∀ j, -1 < μ j) :
    Tendsto (fun t => SS μ t * vv μ t) atTop (𝓝 0) := by
  have := (tendsto_SS μ hμ).mul (tendsto_vv μ hμ)
  simpa using this

end S19A


namespace S19A

open Filter Topology MeasureTheory Set

variable {ι : Type*} [Fintype ι]

section
variable (μ : ι → ℝ) (hμ : ∀ j, -1 < μ j)
include hμ

lemma hd_SS (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (SS μ) (-(SS μ t) * vv μ t) t :=
  hasDerivAt_SS μ t fun j => den_pos _ _ (hμ j) ht

lemma hd_vv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (vv μ) (-(vv μ t) - qq μ t / 2) t :=
  hasDerivAt_vv μ t fun j => (den_pos _ _ (hμ j) ht).ne'

lemma hd_qq (t : ℝ) (ht : 0 ≤ t) : ContinuousAt (qq μ) t := by
  have h : ∀ j ∈ (Finset.univ : Finset ι), HasDerivAt (fun t => ff (μ j) t ^ 2)
      (2 * ff (μ j) t * (-(ff (μ j) t) - ff (μ j) t ^ 2)) t := fun j _ => by
    have := (hasDerivAt_ff (μ j) t (den_pos _ _ (hμ j) ht).ne').pow 2
    exact this.congr_deriv (by push_cast; ring)
  exact (HasDerivAt.fun_sum h).continuousAt

lemma hd_Sv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun t => -(SS μ t * vv μ t))
    (SS μ t * (vv μ t + vv μ t ^ 2 + qq μ t / 2)) t := by
  have := ((hd_SS μ hμ t ht).mul (hd_vv μ hμ t ht)).neg
  exact this.congr_deriv (by ring)

lemma int_Sv (hv : ∀ t, 0 < t → 0 ≤ vv μ t) :
    IntegrableOn (fun t => SS μ t * vv μ t) (Ioi 0) ∧
      ∫ t in Ioi 0, SS μ t * vv μ t = 1 - Sinf μ := by
  have hcont : ContinuousWithinAt (fun t => -SS μ t) (Ici 0) 0 :=
    (hd_SS μ hμ 0 le_rfl).continuousAt.neg.continuousWithinAt
  have hder : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t => -SS μ t) (SS μ x * vv μ x) x :=
    fun x hx => (hd_SS μ hμ x (le_of_lt hx)).neg.congr_deriv (by ring)
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ SS μ x * vv μ x := fun x hx =>
    mul_nonneg (SS_pos μ x).le (hv x hx)
  have hlim : Tendsto (fun t => -SS μ t) atTop (𝓝 (-Sinf μ)) := (tendsto_SS μ hμ).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hder hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hder hpos hlim, SS_zero]
  ring

lemma int_main (a : ℝ) (ha : 0 ≤ a) (hv : ∀ t, 0 < t → 0 ≤ vv μ t) :
    IntegrableOn (fun t => SS μ t * (vv μ t + vv μ t ^ 2 + qq μ t / 2)) (Ioi a) ∧
      ∫ t in Ioi a, SS μ t * (vv μ t + vv μ t ^ 2 + qq μ t / 2) = SS μ a * vv μ a := by
  have hcont : ContinuousWithinAt (fun t => -(SS μ t * vv μ t)) (Ici a) a :=
    (hd_Sv μ hμ a ha).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Ioi a, HasDerivAt (fun t => -(SS μ t * vv μ t))
      (SS μ x * (vv μ x + vv μ x ^ 2 + qq μ x / 2)) x := fun x hx =>
    hd_Sv μ hμ x (ha.trans (le_of_lt hx))
  have hpos : ∀ x ∈ Ioi a, 0 ≤ SS μ x * (vv μ x + vv μ x ^ 2 + qq μ x / 2) := fun x hx => by
    have h1 := hv x (lt_of_le_of_lt ha hx)
    have h2 := qq_nonneg μ x
    exact mul_nonneg (SS_pos μ x).le (by positivity)
  have hlim : Tendsto (fun t => -(SS μ t * vv μ t)) atTop (𝓝 (-0)) := (tendsto_SSvv μ hμ).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hder hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hder hpos hlim]
  ring

lemma int_weighted (t₀ : ℝ) (ht₀ : 0 < t₀) :
    IntervalIntegrable (fun t => Real.exp (t - t₀) * (SS μ t * (vv μ t ^ 2 + qq μ t / 2)))
      volume 0 t₀ ∧
    ∫ t in (0 : ℝ)..t₀, Real.exp (t - t₀) * (SS μ t * (vv μ t ^ 2 + qq μ t / 2)) =
      Real.exp (-t₀) * vv μ 0 - SS μ t₀ * vv μ t₀ := by
  have hder : ∀ x ∈ uIcc 0 t₀, HasDerivAt (fun t => -(Real.exp (t - t₀) * (SS μ t * vv μ t)))
      (Real.exp (x - t₀) * (SS μ x * (vv μ x ^ 2 + qq μ x / 2))) x := by
    intro x hx
    rw [uIcc_of_le ht₀.le] at hx
    have he : HasDerivAt (fun t => Real.exp (t - t₀)) (Real.exp (x - t₀)) x := by
      have := (Real.hasDerivAt_exp (x - t₀)).comp x ((hasDerivAt_id x).sub_const t₀)
      exact this.congr_deriv (by simp)
    have := (he.mul ((hd_SS μ hμ x hx.1).mul (hd_vv μ hμ x hx.1))).neg
    exact this.congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hint : IntervalIntegrable (fun t => Real.exp (t - t₀) * (SS μ t * (vv μ t ^ 2 +
      qq μ t / 2))) volume 0 t₀ := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [uIcc_of_le ht₀.le] at hx
    apply ContinuousAt.continuousWithinAt
    have c1 : ContinuousAt (fun t => Real.exp (t - t₀)) x := by fun_prop
    have c2 := (hd_SS μ hμ x hx.1).continuousAt
    have c3 := (hd_vv μ hμ x hx.1).continuousAt
    have c4 := hd_qq μ hμ x hx.1
    exact c1.mul (c2.mul ((c3.pow 2).add (c4.div_const 2)))
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp only [sub_self, Real.exp_zero, one_mul, zero_sub, SS_zero]
  ring

lemma lint_Sv (hv : ∀ t, 0 < t → 0 ≤ vv μ t) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (SS μ t * vv μ t) = ENNReal.ofReal (1 - Sinf μ) := by
  obtain ⟨hi, he⟩ := int_Sv μ hμ hv
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => mul_nonneg (SS_pos μ x).le (hv x hx))]

lemma lint_main (a : ℝ) (ha : 0 ≤ a) (hv : ∀ t, 0 < t → 0 ≤ vv μ t) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (SS μ t * (vv μ t + vv μ t ^ 2 + qq μ t / 2)) =
      ENNReal.ofReal (SS μ a * vv μ a) := by
  obtain ⟨hi, he⟩ := int_main μ hμ a ha hv
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)]
  have h1 := hv x (lt_of_le_of_lt ha hx)
  have h2 := qq_nonneg μ x
  exact mul_nonneg (SS_pos μ x).le (by positivity)

lemma lint_weighted (t₀ : ℝ) (ht₀ : 0 < t₀) (hv : ∀ t, 0 < t → 0 ≤ vv μ t) :
    ∫⁻ t in Ioc 0 t₀, ENNReal.ofReal (Real.exp (t - t₀) * (SS μ t * (vv μ t ^ 2 + qq μ t / 2))) =
      ENNReal.ofReal (Real.exp (-t₀) * vv μ 0 - SS μ t₀ * vv μ t₀) := by
  obtain ⟨hi, he⟩ := int_weighted μ hμ t₀ ht₀
  rw [← he, intervalIntegral.integral_of_le ht₀.le, ofReal_integral_eq_lintegral_ofReal hi.1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)]
  have h1 := hv x hx.1
  have h2 := qq_nonneg μ x
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (SS_pos μ x).le (by positivity))

end

end S19A


namespace S19B

open LossyGBS S19A Matrix

variable {M : ℕ}

lemma spectral (A : Cov M) (hA : Aᵀ = A) :
    ∃ (U : Cov M) (μ : Quad M → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal μ * Uᵀ := by
  have hH : A.IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  refine ⟨(hH.eigenvectorUnitary : Cov M), hH.eigenvalues, ?_, ?_, ?_⟩
  · have := (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · have := (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have e : (RCLike.ofReal ∘ hH.eigenvalues : Quad M → ℝ) = hH.eigenvalues := by
      funext j; simp
    rw [e] at this
    exact this

section
variable (U : Cov M) (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
include hU1 hU2

lemma conj_mul (X Y : Cov M) : (U * X * Uᵀ) * (U * Y * Uᵀ) = U * (X * Y) * Uᵀ := by
  calc (U * X * Uᵀ) * (U * Y * Uᵀ) = U * X * (Uᵀ * U) * Y * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (X * Y) * Uᵀ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma conj_one : U * 1 * Uᵀ = 1 := by rw [Matrix.mul_one, hU2]

lemma det_conj (X : Cov M) : (U * X * Uᵀ).det = X.det := by
  rw [Matrix.det_mul, Matrix.det_mul]
  have h : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU2, Matrix.det_one]
  calc U.det * X.det * Uᵀ.det = (U.det * Uᵀ.det) * X.det := by ring
    _ = X.det := by rw [h, one_mul]

lemma trace_conj (X : Cov M) : (U * X * Uᵀ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]

lemma inv_conj (X Xi : Cov M) (h : X * Xi = 1) : (U * X * Uᵀ)⁻¹ = U * Xi * Uᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [conj_mul U hU1 hU2, h, conj_one U hU1 hU2]

end

/-- Matrix quantities of the sampler in terms of the spectrum. -/
lemma spec_facts (A : Cov M) (U : Cov M) (μ : Quad M → ℝ) (hU1 : Uᵀ * U = 1)
    (hU2 : U * Uᵀ = 1) (hA : A = U * diagonal μ * Uᵀ) (t : ℝ) (hd : ∀ j, den (μ j) t ≠ 0) :
    (1 + (1 - Real.exp (-t)) • A).det = ∏ j, den (μ j) t ∧
    LossyGBS.flow t A = U * diagonal (fun j => ff (μ j) t) * Uᵀ := by
  have hone : (1 : Cov M) + (1 - Real.exp (-t)) • A =
      U * diagonal (fun j => den (μ j) t) * Uᵀ := by
    rw [hA, ← conj_one U hU1 hU2, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul,
      ← Matrix.mul_add]
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    have e : (fun i => 1 + ((1 - Real.exp (-t)) • μ) i) = fun j => den (μ j) t := by
      funext j; simp [den, cc]
    rw [e]
  refine ⟨?_, ?_⟩
  · rw [hone, det_conj U hU1 hU2, Matrix.det_diagonal]
  · unfold LossyGBS.flow
    rw [hone, inv_conj U hU1 hU2 _ (diagonal fun j => (den (μ j) t)⁻¹) (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext j; exact mul_inv_cancel₀ (hd j))]
    rw [hA, conj_mul U hU1 hU2, Matrix.diagonal_mul_diagonal, ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    have e : (Real.exp (-t) • fun i => μ i * (den (μ i) t)⁻¹) = fun j => ff (μ j) t := by
      funext j; simp only [Pi.smul_apply, smul_eq_mul, ff]; ring
    rw [e]

end S19B


namespace S19B

open LossyGBS S19A Matrix

variable {M : ℕ}

section
variable (A U : Cov M) (μ : Quad M → ℝ) (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
  (hA : A = U * diagonal μ * Uᵀ)
include hU1 hU2 hA

lemma det_lin (c : ℝ) : (1 + c • A).det = ∏ j, (1 + c * μ j) := by
  have hone : (1 : Cov M) + c • A = U * diagonal (fun j => 1 + c * μ j) * Uᵀ := by
    rw [hA, ← conj_one U hU1 hU2, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul,
      ← Matrix.mul_add]
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    have e : (fun i => 1 + (c • μ) i) = fun j => 1 + c * μ j := by
      funext j; simp
    rw [e]
  rw [hone, det_conj U hU1 hU2, Matrix.det_diagonal]

lemma survival_eq (t : ℝ) (hpos : ∀ j, 0 < den (μ j) t) : survival A t = SS μ t := by
  unfold survival
  rw [(spec_facts A U μ hU1 hU2 hA t fun j => (hpos j).ne').1,
    Real.rpow_def_of_pos (Finset.prod_pos fun j _ => hpos j),
    Real.log_prod (fun j _ => (hpos j).ne')]
  unfold SS
  congr 1
  ring

lemma stopProb_eq (hμ : ∀ j, -1 < μ j) : stopProb A = Sinf μ := by
  unfold stopProb
  have h := det_lin A U μ hU1 hU2 hA 1
  rw [one_smul] at h
  have hpos : ∀ j, 0 < 1 + 1 * μ j := fun j => by linarith [hμ j]
  rw [h, Real.rpow_def_of_pos (Finset.prod_pos fun j _ => hpos j),
    Real.log_prod (fun j _ => (hpos j).ne')]
  unfold Sinf
  congr 1
  simp only [one_mul]
  ring

lemma trace_flow (t : ℝ) (hd : ∀ j, den (μ j) t ≠ 0) :
    (LossyGBS.flow t A).trace = 2 * vv μ t ∧
      (LossyGBS.flow t A * LossyGBS.flow t A).trace = qq μ t := by
  rw [(spec_facts A U μ hU1 hU2 hA t hd).2]
  refine ⟨?_, ?_⟩
  · rw [trace_conj U hU1 hU2, Matrix.trace_diagonal]
    unfold vv; ring
  · rw [conj_mul U hU1 hU2, trace_conj U hU1 hU2, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    unfold qq
    exact Finset.sum_congr rfl fun j _ => by ring

lemma flow_transpose (t : ℝ) (hd : ∀ j, den (μ j) t ≠ 0) :
    (LossyGBS.flow t A)ᵀ = LossyGBS.flow t A := by
  rw [(spec_facts A U μ hU1 hU2 hA t hd).2, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

end

lemma sum_rate (F : Cov M) : ∑ i, rate F i = F.trace / 2 := by
  unfold rate
  rw [← Finset.sum_div, ← Matrix.trace_sum, ← Finset.sum_mul, S13A.modeProj_sum, Matrix.one_mul]

/-- The one-step potential bound. -/
lemma rate_reset_bound (F : Cov M) (hF : Fᵀ = F) (hr : ∀ i, 0 ≤ rate F i) :
    ∑ i, rate F i * (1 + (reset F i).trace / 2) ≤
      F.trace / 2 + (F.trace / 2) ^ 2 + (F * F).trace / 2 := by
  have hjump : ∀ i, rate F i * (jump F i).trace ≤ (modeProj i * (F * F)).trace := by
    intro i
    unfold jump
    rw [Matrix.trace_smul, smul_eq_mul]
    have hFF : (F * F).PosSemidef := by
      have := (Matrix.PosSemidef.one (n := Quad M) (R := ℝ)).conjTranspose_mul_mul_same F
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hF, Matrix.mul_one] at this
    have hnn : 0 ≤ (modeProj i * (F * F)).trace :=
      S13B.trace_mul_psd_nonneg _ _ (S13E.modeProj_psd i) hFF
    by_cases h0 : rate F i = 0
    · rw [h0, zero_mul]; exact hnn
    · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      rw [show F * modeProj i * F = (F * modeProj i) * F from rfl, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hreset : ∀ i, (reset F i).trace = F.trace + (jump F i).trace := fun i => by
    unfold reset; rw [Matrix.trace_add]
  have hsumF : ∑ i, (modeProj i * (F * F)).trace = (F * F).trace := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, S13A.modeProj_sum, Matrix.one_mul]
  have e : ∑ i, rate F i * (1 + (reset F i).trace / 2) =
      ∑ i, rate F i + (F.trace / 2) * ∑ i, rate F i + (∑ i, rate F i * (jump F i).trace) / 2 := by
    simp only [hreset]
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, sum_rate]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hjump i
  rw [hsumF] at this
  nlinarith

end S19B


namespace S19C

open S13A S13B S13C S13D S13E

variable {M N : ℕ}

lemma key_scalar' (r η t : ℝ) (hr : 0 < r) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ht : 0 ≤ t) :
    0 ≤ Fsc t (η * pr r) ∧ 0 ≤ -Fsc t (-(η * dr r)) ∧ -Fsc t (-(η * dr r)) < 1 ∧
    -Fsc t (-(η * dr r)) ≤ Fsc t (η * pr r) ∧
    0 < 1 + (1 - Real.exp (-t)) * (η * pr r) ∧ 0 < 1 + (1 - Real.exp (-t)) * (-(η * dr r)) := by
  have hp := pr_pos r hr
  have hd := dr_pos r hr
  have hd2 := dr_lt_half r
  have hpd := pr_dr r
  have hsub : pr r - dr r = 2 * n0 r := by unfold pr dr; ring
  have hn0 : 0 < n0 r := n0_pos r hr
  set v := Real.exp (-t) with hv
  have hv0 : 0 < v := Real.exp_pos _
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set A := 1 + (1 - v) * (η * pr r) with hAdef
  set B := 1 + (1 - v) * (-(η * dr r)) with hBdef
  have hA : 0 < A := by
    have : 0 ≤ (1 - v) * (η * pr r) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hηd : η * dr r < 1 / 2 := by nlinarith
  have hB : 1 / 2 < B := by
    have : (1 - v) * (η * dr r) ≤ 1 * (η * dr r) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    simp only [hBdef]; nlinarith
  have eβ₁ : Fsc t (η * pr r) = v * (η * pr r) / A := rfl
  have eβ₂ : -Fsc t (-(η * dr r)) = v * (η * dr r) / B := by
    rw [Fsc]; ring
  refine ⟨by rw [eβ₁]; positivity, ?_, ?_, ?_, hA, by linarith⟩
  · rw [eβ₂]; have : 0 < B := by linarith
    positivity
  · rw [eβ₂, div_lt_one (by linarith)]
    have : v * (η * dr r) ≤ 1 * (η * dr r) := mul_le_mul_of_nonneg_right hv1 (by positivity)
    linarith
  · rw [eβ₁, eβ₂, div_le_div_iff₀ (by linarith) hA]
    have key : v * (η * dr r) * A - v * (η * pr r) * B =
        -(2 * v * η * n0 r * (1 - (1 - v) * η)) := by
      simp only [hAdef, hBdef]
      linear_combination (-(v * η)) * hsub + (2 * v * η * ((1 - v) * η)) * hpd
    have h1 : 0 ≤ 1 - (1 - v) * η := by nlinarith
    have h2 : 0 ≤ 2 * v * η * n0 r * (1 - (1 - v) * η) := by positivity
    linarith

lemma invariant' (r : ℝ) (hr : 0 < r) (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (K : Cov M) (t : ℝ)
    (hK : Reachable (initialCov r η V) K t) :
    0 ≤ t ∧ Kᵀ = K ∧ occProj V * K = K ∧ K * occProj V = K ∧
      (K - Kb r η V t).PosSemidef := by
  induction hK with
  | init =>
    rw [initialCov_eq]
    refine ⟨le_rfl, OEO_transpose V _ (D2_transpose _ _), ?_, ?_, ?_⟩
    · unfold Kb; rw [P_eq_OEO V hV, OEO_mul V hV, Matrix.one_mul]
    · unfold Kb; rw [P_eq_OEO V hV, OEO_mul V hV, Matrix.mul_one]
    · rw [sub_self]; exact Matrix.PosSemidef.zero
  | @flow K t τ hK hτ ih =>
    obtain ⟨ht, hKt, hPK, hKP, hKb⟩ := ih
    rcases hτ.eq_or_lt with h0 | hτpos
    · subst h0
      have hf : LossyGBS.flow 0 K = K := by simp [LossyGBS.flow]
      rw [hf, add_zero]
      exact ⟨ht, hKt, hPK, hKP, hKb⟩
    set c := 1 - Real.exp (-τ) with hc
    have hc0 : 0 < c := by
      rw [hc, sub_pos]
      have := Real.exp_lt_exp.mpr (show -τ < 0 by linarith); rwa [Real.exp_zero] at this
    have hc1 : c < 1 := by rw [hc]; have := Real.exp_pos (-τ); linarith
    obtain ⟨hb1, hb2, hb21, -, hA, hB⟩ := key_scalar' r η t hr hη0 hη1 ht
    obtain ⟨-, -, -, -, hA', hB'⟩ := key_scalar' r η (t + τ) hr hη0 hη1 (by linarith)
    set β₁ := Fsc t (η * pr r) with hβ₁
    set β₂ := -Fsc t (-(η * dr r)) with hβ₂
    have hKbt : Kb r η V t = realify V * D2 N β₁ (-β₂) * (realify V)ᵀ := by
      unfold Kb; rw [hβ₂, neg_neg]
    -- `1 + c Kb` is positive definite
    have hpdb : ((1 : Cov M) + c • Kb r η V t).PosDef := by
      rw [hKbt, one_add_OEO V hV, one_add_D2]
      refine pd_OEO_compl V hV _ _ (by nlinarith) ?_
      have : c * β₂ < 1 := by nlinarith
      linarith
    have hpdK : ((1 : Cov M) + c • K).PosDef := by
      have e : (1 : Cov M) + c • K = (1 + c • Kb r η V t) + c • (K - Kb r η V t) := by
        rw [smul_sub]; abel
      rw [e]
      exact hpdb.add_posSemidef (hKb.smul hc0.le)
    have huK : IsUnit ((1 : Cov M) + c • K).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hpdK.isUnit
    have hub : IsUnit ((1 : Cov M) + c • Kb r η V t).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hpdb.isUnit
    -- the base trajectory is mapped to itself
    have hflowb : LossyGBS.flow τ (Kb r η V t) = Kb r η V (t + τ) := by
      rw [hKbt, flow_D2 V hV τ β₁ (-β₂) (by nlinarith) (by
        have : c * β₂ < 1 := by nlinarith
        intro h; nlinarith)]
      unfold Kb
      rw [hβ₁, hβ₂, neg_neg, Fsc_comp t τ _ hA.ne' hA'.ne', Fsc_comp t τ _ hB.ne' hB'.ne']
    have hfK : LossyGBS.flow τ K = (Real.exp (-τ) * c⁻¹) • (1 - (1 + c • K)⁻¹) := by
      unfold LossyGBS.flow
      rw [← hc, flow_formula K c hc0.ne' huK, smul_smul]
    have hfb : LossyGBS.flow τ (Kb r η V t) =
        (Real.exp (-τ) * c⁻¹) • (1 - (1 + c • Kb r η V t)⁻¹) := by
      unfold LossyGBS.flow
      rw [← hc, flow_formula _ c hc0.ne' hub, smul_smul]
    refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
    · -- symmetry
      rw [hfK, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.transpose_smul, hKt]
    · unfold LossyGBS.flow
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hPK]
    · unfold LossyGBS.flow
      rw [Matrix.smul_mul, Matrix.mul_assoc, ← hc]
      have hcomm : (1 + c • K) * occProj V = occProj V * (1 + c • K) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, hKP, hPK]
      rw [inv_comm_of_comm _ _ hcomm huK, ← Matrix.mul_assoc, hKP]
    · rw [← hflowb, hfK, hfb, ← smul_sub]
      have hinv := inv_antitone ((1 : Cov M) + c • K) (1 + c • Kb r η V t) hpdK hpdb (by
        have e : (1 + c • K) - (1 + c • Kb r η V t) = c • (K - Kb r η V t) := by
          rw [smul_sub]; abel
        rw [e]; exact hKb.smul hc0.le)
      have e2 : (1 - (1 + c • K)⁻¹) - (1 - (1 + c • Kb r η V t)⁻¹) =
          (1 + c • Kb r η V t)⁻¹ - (1 + c • K)⁻¹ := by abel
      rw [e2]
      exact hinv.smul (by positivity)
  | @click K t i hK hrate ih =>
    obtain ⟨ht, hKt, hPK, hKP, hKb⟩ := ih
    have hj := jump_psd K hKt i hrate.le
    refine ⟨ht, ?_, ?_, ?_, ?_⟩
    · unfold reset jump
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        hKt, modeProj_transpose, Matrix.mul_assoc]
    · unfold reset jump
      rw [Matrix.mul_add, Matrix.mul_smul, hPK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPK]
    · unfold reset jump
      rw [Matrix.add_mul, Matrix.smul_mul, hKP, Matrix.mul_assoc, hKP]
    · unfold reset
      rw [add_sub_right_comm]
      exact hKb.add hj

end S19C


namespace S19C

open LossyGBS S13A S13B S13C S13D S13E S19A S19B Matrix

variable {M N : ℕ}

section
variable (r : ℝ) (hr : 0 < r) (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) (η : ℝ)
  (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
include hr hV hη0 hη1

lemma class_rate (K : Cov M) (t : ℝ) (hK : Reachable (initialCov r η V) K t) (i : Fin M) :
    0 ≤ rate K i := by
  obtain ⟨ht, hKt, hPK, hKP, hKb⟩ := invariant' r hr V hV η hη0 hη1 K t hK
  obtain ⟨hb1, hb2, hb21, hb12, -, -⟩ := key_scalar' r η t hr hη0 hη1 ht
  unfold rate
  have h1 : 0 ≤ (modeProj i * (K - Kb r η V t)).trace :=
    trace_mul_psd_nonneg _ _ (modeProj_psd i) hKb
  have h2 : (modeProj i * Kb r η V t).trace =
      (Fsc t (η * pr r) + Fsc t (-(η * dr r))) * ell V i := by
    unfold Kb; rw [trace_Pi_OEOt, trace_A_D2]
  have h3 := ell_nonneg V i
  rw [Matrix.mul_sub, Matrix.trace_sub, h2] at h1
  have : 0 ≤ (Fsc t (η * pr r) + Fsc t (-(η * dr r))) * ell V i :=
    mul_nonneg (by linarith) h3
  linarith

lemma class_shift (K : Cov M) (t : ℝ) (hK : Reachable (initialCov r η V) K t) :
    Kᵀ = K ∧ ∃ β : ℝ, β < 1 ∧ (K + β • (1 : Cov M)).PosSemidef := by
  obtain ⟨ht, hKt, hPK, hKP, hKb⟩ := invariant' r hr V hV η hη0 hη1 K t hK
  obtain ⟨hb1, hb2, hb21, hb12, -, -⟩ := key_scalar' r η t hr hη0 hη1 ht
  set β₁ := Fsc t (η * pr r) with hβ₁
  set β₂ := -Fsc t (-(η * dr r)) with hβ₂
  refine ⟨hKt, β₂, hb21, ?_⟩
  have hKbe : Kb r η V t = realify V * D2 N β₁ (-β₂) * (realify V)ᵀ := by
    unfold Kb; rw [hβ₂, neg_neg]
  have hD : D2 N (β₁ + β₂) 0 = D2 N β₁ (-β₂) + β₂ • D2 N 1 1 := by
    rw [D2_smul, D2_add]; congr 1 <;> ring
  have h1 : realify V * D2 N (β₁ + β₂) 0 * (realify V)ᵀ =
      Kb r η V t + β₂ • occProj V := by
    rw [hD, hKbe, P_eq_OEO V hV, ← D2_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  have e : K + β₂ • (1 : Cov M) = (K - Kb r η V t) +
      (realify V * D2 N (β₁ + β₂) 0 * (realify V)ᵀ + β₂ • (1 - occProj V)) := by
    rw [h1, smul_sub]; abel
  rw [e]
  have hQ : (1 - occProj V).PosSemidef := by
    have := (Matrix.PosSemidef.one (n := Quad M) (R := ℝ)).conjTranspose_mul_mul_same
      (1 - occProj V)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_one, P_transpose, Matrix.mul_one, compl_sq V hV] at this
  exact hKb.add ((OEO_psd V hV _ (D2_psd _ _ (by linarith) le_rfl)).add (hQ.smul hb2))

lemma class_spec (K : Cov M) (t : ℝ) (hK : Reachable (initialCov r η V) K t) :
    Kᵀ = K ∧ ∃ (U : Cov M) (μ : Quad M → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      K = U * diagonal μ * Uᵀ ∧ ∀ j, -1 < μ j := by
  obtain ⟨hKt, β, hβ, hpsd⟩ := class_shift r hr V hV η hη0 hη1 K t hK
  obtain ⟨U, μ, hU1, hU2, hKe⟩ := spectral K hKt
  refine ⟨hKt, U, μ, hU1, hU2, hKe, fun j => ?_⟩
  have h := hpsd.conjTranspose_mul_mul_same U
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have e : Uᵀ * (K + β • (1 : Cov M)) * U = diagonal μ + β • (1 : Cov M) := by
    rw [hKe, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU1]
    congr 1
    calc Uᵀ * (U * diagonal μ * Uᵀ) * U = (Uᵀ * U) * diagonal μ * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal μ := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have hd := h.diag_nonneg (i := j)
  rw [e] at hd
  simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hd
  linarith

lemma class_step (K : Cov M) (t : ℝ) (hK : Reachable (initialCov r η V) K t) (τ : ℝ)
    (hτ : 0 ≤ τ) (i : Fin M) :
    Reachable (initialCov r η V) (reset (LossyGBS.flow τ K) i) (t + τ) := by
  have hf := Reachable.flow τ hK hτ
  rcases (class_rate r hr V hV η hη0 hη1 _ _ hf i).lt_or_eq with h | h
  · exact Reachable.click i hf h
  · have e : reset (LossyGBS.flow τ K) i = LossyGBS.flow τ K := by
      unfold reset jump; rw [← h, _root_.inv_zero, zero_smul, add_zero]
    rw [e]; exact hf

/-- Spectral data of a reachable state and the sampler quantities. -/
lemma class_analytic (K : Cov M) (t : ℝ) (hK : Reachable (initialCov r η V) K t) :
    ∃ μ : Quad M → ℝ, (∀ j, -1 < μ j) ∧
      (∀ τ, 0 ≤ τ → survival K τ = SS μ τ) ∧ stopProb K = Sinf μ ∧
      (∀ τ, 0 ≤ τ → ∑ i, rate (LossyGBS.flow τ K) i = vv μ τ) ∧
      (∀ τ, 0 ≤ τ → 0 ≤ vv μ τ) ∧ K.trace / 2 = vv μ 0 ∧
      (∀ τ, 0 ≤ τ → ∑ i, rate (LossyGBS.flow τ K) i *
        (1 + (reset (LossyGBS.flow τ K) i).trace / 2) ≤
          vv μ τ + vv μ τ ^ 2 + qq μ τ / 2) := by
  obtain ⟨hKt, U, μ, hU1, hU2, hKe, hμ⟩ := class_spec r hr V hV η hη0 hη1 K t hK
  have hden : ∀ τ, 0 ≤ τ → ∀ j, 0 < den (μ j) τ := fun τ hτ j => den_pos _ _ (hμ j) hτ
  have hsum : ∀ τ, 0 ≤ τ → ∑ i, rate (LossyGBS.flow τ K) i = vv μ τ := fun τ hτ => by
    rw [sum_rate, (trace_flow K U μ hU1 hU2 hKe τ fun j => (hden τ hτ j).ne').1]; ring
  refine ⟨μ, hμ, fun τ hτ => survival_eq K U μ hU1 hU2 hKe τ (hden τ hτ),
    stopProb_eq K U μ hU1 hU2 hKe hμ, hsum, fun τ hτ => ?_, ?_, fun τ hτ => ?_⟩
  · rw [← hsum τ hτ]
    exact Finset.sum_nonneg fun i _ =>
      class_rate r hr V hV η hη0 hη1 _ _ (Reachable.flow τ hK hτ) i
  · have h0 : LossyGBS.flow 0 K = K := by simp [LossyGBS.flow]
    have := (trace_flow K U μ hU1 hU2 hKe 0 fun j => (hden 0 le_rfl j).ne').1
    rw [h0] at this
    rw [this]; ring
  · have hF := flow_transpose K U μ hU1 hU2 hKe τ fun j => (hden τ hτ j).ne'
    have hr' := fun i => class_rate r hr V hV η hη0 hη1 _ _ (Reachable.flow τ hK hτ) i
    have hb := rate_reset_bound _ hF hr'
    obtain ⟨h1, h2⟩ := trace_flow K U μ hU1 hU2 hKe τ fun j => (hden τ hτ j).ne'
    rw [h1, h2] at hb
    have e : 2 * vv μ τ / 2 = vv μ τ := by ring
    rw [e] at hb
    exact hb

end

end S19C


namespace S19D

open LossyGBS S19A S19B S19C MeasureTheory Set
open scoped ENNReal

variable {M N : ℕ}

/-- Total mass of the `L`-click part with last-click time in `A`. -/
noncomputable def Tot (L : ℕ) (K : Cov M) (s : ℝ) (A : Set ℝ) : ℝ≥0∞ :=
  ∑' n : Fin M → ℕ, samplerJoint L K s A n

/-- The click density. -/
noncomputable def Gd (K : Cov M) (i : Fin M) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (survival K t * rate (LossyGBS.flow t K) i)

lemma Tot_zero (K : Cov M) (s : ℝ) (A : Set ℝ) :
    Tot 0 K s A = A.indicator (fun _ => ENNReal.ofReal (stopProb K)) s := by
  unfold Tot
  simp only [samplerJoint]
  exact tsum_ite_eq (0 : Fin M → ℕ) _

lemma tsum_lintegral_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ι → α → ℝ≥0∞) : ∑' i, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑' i, f i a ∂μ := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  calc ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert b s hb ih =>
          rw [Finset.sum_insert hb]
          have e : (fun a => ∑ i ∈ insert b s, f i a) = fun a => f b a + ∑ i ∈ s, f i a := by
            funext a; rw [Finset.sum_insert hb]
          rw [e]
          exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
    _ ≤ ∫⁻ a, ∑' i, f i a ∂μ := lintegral_mono fun a => ENNReal.sum_le_tsum _

lemma sum_lintegral_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (f : ι → α → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    have e : (fun a => ∑ i ∈ insert b s, f i a) = fun a => f b a + ∑ i ∈ s, f i a := by
      funext a; rw [Finset.sum_insert hb]
    rw [e]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

lemma addSingle_inj (i : Fin M) : Function.Injective (fun m : Fin M → ℕ => m + Pi.single i 1) := by
  intro a b h
  funext j
  have := congrFun h j
  simpa using this

lemma reindex (i : Fin M) (H : (Fin M → ℕ) → ℝ≥0∞) :
    ∑' n : Fin M → ℕ, (if 0 < n i then H (n - Pi.single i 1) else 0) = ∑' m, H m := by
  have h := (addSingle_inj i).tsum_eq (f := fun n : Fin M → ℕ =>
    if 0 < n i then H (n - Pi.single i 1) else 0) (by
      intro n hn
      have hpos : 0 < n i := by
        by_contra h; apply hn; simp [h]
      refine ⟨n - Pi.single i 1, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj])
  rw [← h]
  refine tsum_congr fun m => ?_
  have h1 : 0 < (m + Pi.single i 1 : Fin M → ℕ) i := by simp
  rw [if_pos h1]
  congr 1
  funext j
  simp

/-- One-step recursion (upper bound, no measurability needed). -/
lemma Tot_succ_le (L : ℕ) (K : Cov M) (s : ℝ) (A : Set ℝ) :
    Tot (L + 1) K s A ≤ ∑ i, ∫⁻ t in Ioi 0, Gd K i t *
      Tot L (reset (LossyGBS.flow t K) i) (s + t) A := by
  unfold Tot
  simp only [samplerJoint]
  rw [Summable.tsum_finsetSum fun i _ => ENNReal.summable]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [reindex i (fun m => ∫⁻ t in Ioi 0, ENNReal.ofReal (survival K t *
    rate (LossyGBS.flow t K) i) * samplerJoint L (reset (LossyGBS.flow t K) i) (s + t) A m)]
  refine (tsum_lintegral_le _ _).trans (le_of_eq ?_)
  refine lintegral_congr fun t => ?_
  rw [ENNReal.tsum_mul_left]
  rfl

end S19D


namespace S19D

open LossyGBS S13A S19A S19B S19C MeasureTheory Set
open scoped ENNReal

variable {M N : ℕ}

lemma joint_zero_of_ne (L : ℕ) : ∀ (K : Cov M) (s : ℝ) (A : Set ℝ) (n : Fin M → ℕ),
    clickCount n ≠ L → samplerJoint L K s A n = 0 := by
  induction L with
  | zero =>
    intro K s A n hn
    simp only [samplerJoint]
    rw [if_neg]
    intro h; apply hn; rw [h]; simp [clickCount]
  | succ L ih =>
    intro K s A n hn
    simp only [samplerJoint]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · have : clickCount (n - Pi.single i 1) ≠ L := by
        intro h; apply hn
        have e : clickCount n = clickCount (n - Pi.single i 1) + 1 := by
          unfold clickCount
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
            ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
          have hrest : ∑ x ∈ Finset.univ.erase i, (n - Pi.single i 1 : Fin M → ℕ) x =
              ∑ x ∈ Finset.univ.erase i, n x :=
            Finset.sum_congr rfl fun x hx => by
              show (n - Pi.single i 1 : Fin M → ℕ) x = n x
              simp [Finset.ne_of_mem_erase hx]
          rw [hrest]; simp; omega
        omega
      simp [ih _ _ _ _ this]
    · rfl

section
variable (r : ℝ) (hr : 0 < r) (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) (η : ℝ)
  (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
include hr hV hη0 hη1

lemma trace_half_nonneg (K : Cov M) (t : ℝ) (hK : Reachable (initialCov r η V) K t) :
    0 ≤ K.trace / 2 := by
  rw [← sum_rate]
  exact Finset.sum_nonneg fun i _ => class_rate r hr V hV η hη0 hη1 K t hK i

lemma Sinf_le_one (μ : Quad M → ℝ) (hμ : ∀ j, -1 < μ j) (hv : ∀ τ, 0 < τ → 0 ≤ vv μ τ) :
    0 ≤ Sinf μ ∧ Sinf μ ≤ 1 := by
  obtain ⟨hi, he⟩ := int_Sv μ hμ hv
  have : 0 ≤ ∫ t in Ioi 0, SS μ t * vv μ t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (SS_pos μ t).le (hv t ht)
  exact ⟨(Real.exp_pos _).le, by linarith⟩

lemma sumG (K : Cov M) (t : ℝ) (hK : Reachable (initialCov r η V) K t) (μ : Quad M → ℝ)
    (hsurv : ∀ τ, 0 ≤ τ → survival K τ = SS μ τ)
    (hsum : ∀ τ, 0 ≤ τ → ∑ i, rate (LossyGBS.flow τ K) i = vv μ τ) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∑ i, Gd K i τ = ENNReal.ofReal (SS μ τ * vv μ τ) := by
  unfold Gd
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      0 ≤ survival K τ * rate (LossyGBS.flow τ K) i := by
    intro i _
    rw [hsurv τ hτ]
    exact mul_nonneg (SS_pos μ τ).le
      (class_rate r hr V hV η hη0 hη1 _ _ (Reachable.flow τ hK hτ) i)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.mul_sum, hsum τ hτ, hsurv τ hτ]

lemma sumG_bracket (K : Cov M) (t : ℝ) (hK : Reachable (initialCov r η V) K t)
    (μ : Quad M → ℝ) (hsurv : ∀ τ, 0 ≤ τ → survival K τ = SS μ τ)
    (hbd : ∀ τ, 0 ≤ τ → ∑ i, rate (LossyGBS.flow τ K) i *
      (1 + (reset (LossyGBS.flow τ K) i).trace / 2) ≤ vv μ τ + vv μ τ ^ 2 + qq μ τ / 2)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    ∑ i, Gd K i τ * (1 + ENNReal.ofReal ((reset (LossyGBS.flow τ K) i).trace / 2)) ≤
      ENNReal.ofReal (SS μ τ * (vv μ τ + vv μ τ ^ 2 + qq μ τ / 2)) := by
  have hrate := fun i => class_rate r hr V hV η hη0 hη1 _ _ (Reachable.flow τ hK hτ) i
  have htr := fun i => trace_half_nonneg r hr V hV η hη0 hη1 _ _
    (class_step r hr V hV η hη0 hη1 K t hK τ hτ i)
  have hS := SS_pos μ τ
  unfold Gd
  have e : ∀ i, ENNReal.ofReal (survival K τ * rate (LossyGBS.flow τ K) i) *
      (1 + ENNReal.ofReal ((reset (LossyGBS.flow τ K) i).trace / 2)) =
      ENNReal.ofReal (SS μ τ * (rate (LossyGBS.flow τ K) i *
        (1 + (reset (LossyGBS.flow τ K) i).trace / 2))) := by
    intro i
    rw [hsurv τ hτ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (htr i),
      ← ENNReal.ofReal_mul (mul_nonneg hS.le (hrate i))]
    congr 1; ring
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hS.le
    (mul_nonneg (hrate i) (by linarith [htr i])), ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hbd τ hτ) hS.le)

/-- Finite-horizon mass is at most one. -/
lemma mass_le (L : ℕ) : ∀ (K : Cov M) (t s : ℝ), Reachable (initialCov r η V) K t →
    ∑ l ∈ Finset.range (L + 1), Tot l K s univ ≤ 1 := by
  induction L with
  | zero =>
    intro K t s hK
    obtain ⟨μ, hμ, hsurv, hstop, hsum, hv, -, -⟩ := class_analytic r hr V hV η hη0 hη1 K t hK
    rw [Finset.sum_range_one, Tot_zero, Set.indicator_of_mem (Set.mem_univ _), hstop]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Sinf_le_one r hr V hV η hη0 hη1 μ hμ
      fun τ hτ => hv τ hτ.le).2
  | succ L ih =>
    intro K t s hK
    obtain ⟨μ, hμ, hsurv, hstop, hsum, hv, -, -⟩ := class_analytic r hr V hV η hη0 hη1 K t hK
    have hS := Sinf_le_one r hr V hV η hη0 hη1 μ hμ fun τ hτ => hv τ hτ.le
    rw [Finset.sum_range_succ', Tot_zero, Set.indicator_of_mem (Set.mem_univ _), hstop]
    have h1 : ∑ l ∈ Finset.range (L + 1), Tot (l + 1) K s univ ≤
        ∑ i, ∫⁻ τ in Ioi 0, Gd K i τ := by
      calc ∑ l ∈ Finset.range (L + 1), Tot (l + 1) K s univ
          ≤ ∑ l ∈ Finset.range (L + 1), ∑ i, ∫⁻ τ in Ioi 0, Gd K i τ *
              Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ :=
            Finset.sum_le_sum fun l _ => Tot_succ_le l K s univ
        _ = ∑ i, ∑ l ∈ Finset.range (L + 1), ∫⁻ τ in Ioi 0, Gd K i τ *
              Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ := Finset.sum_comm
        _ ≤ ∑ i, ∫⁻ τ in Ioi 0, ∑ l ∈ Finset.range (L + 1), Gd K i τ *
              Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ :=
            Finset.sum_le_sum fun i _ => sum_lintegral_le _ _ _
        _ ≤ ∑ i, ∫⁻ τ in Ioi 0, Gd K i τ := by
            refine Finset.sum_le_sum fun i _ => setLIntegral_mono' measurableSet_Ioi
              fun τ hτ => ?_
            rw [← Finset.mul_sum]
            calc Gd K i τ * ∑ l ∈ Finset.range (L + 1),
                  Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ ≤ Gd K i τ * 1 := by
                  gcongr
                  exact ih _ (t + τ) (s + τ)
                    (class_step r hr V hV η hη0 hη1 K t hK τ (le_of_lt hτ) i)
              _ = Gd K i τ := mul_one _
    have h2 : ∑ i, ∫⁻ τ in Ioi 0, Gd K i τ ≤ ENNReal.ofReal (1 - Sinf μ) := by
      refine (sum_lintegral_le _ _ _).trans (le_of_eq ?_)
      rw [← lint_Sv μ hμ fun τ hτ => hv τ hτ.le]
      refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
      exact sumG r hr V hV η hη0 hη1 K t hK μ hsurv hsum τ (le_of_lt hτ)
    calc ∑ l ∈ Finset.range (L + 1), Tot (l + 1) K s univ + ENNReal.ofReal (Sinf μ)
        ≤ ENNReal.ofReal (1 - Sinf μ) + ENNReal.ofReal (Sinf μ) := add_le_add (h1.trans h2) le_rfl
      _ = 1 := by
          rw [← ENNReal.ofReal_add (by linarith [hS.2]) hS.1]; simp

end

end S19D


namespace S19A

open Filter Topology MeasureTheory Set

variable {ι : Type*} [Fintype ι]

/-- The weight `w(s') = exp(-(T - s')⁺)`. -/
noncomputable def wt (T s' : ℝ) : ℝ := Real.exp (-(max (T - s') 0))

lemma late_int (μ : ι → ℝ) (hμ : ∀ j, -1 < μ j) (hv : ∀ t, 0 < t → 0 ≤ vv μ t) (T s : ℝ) :
    ∫⁻ τ in Ioi 0, ENNReal.ofReal (SS μ τ * (vv μ τ * (if T < s + τ then 1 else 0) +
      wt T (s + τ) * (vv μ τ ^ 2 + qq μ τ / 2))) ≤
      ENNReal.ofReal (vv μ 0 * wt T s) := by
  rcases le_or_gt T s with hTs | hTs
  · have e : ∀ τ ∈ Ioi (0 : ℝ), SS μ τ * (vv μ τ * (if T < s + τ then 1 else 0) +
        wt T (s + τ) * (vv μ τ ^ 2 + qq μ τ / 2)) =
        SS μ τ * (vv μ τ + vv μ τ ^ 2 + qq μ τ / 2) := by
      intro τ hτ
      have h1 : T < s + τ := by simp only [mem_Ioi] at hτ; linarith
      have h2 : wt T (s + τ) = 1 := by
        unfold wt; rw [max_eq_right (by linarith), neg_zero, Real.exp_zero]
      rw [if_pos h1, h2]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun τ hτ => congrArg ENNReal.ofReal (e τ hτ)), lint_main μ hμ 0 le_rfl hv, SS_zero]
    apply le_of_eq
    unfold wt; rw [max_eq_right (by linarith), neg_zero, Real.exp_zero]; ring_nf
  · set t₀ := T - s with ht₀
    have ht₀p : 0 < t₀ := by linarith
    rw [← Ioc_union_Ioi_eq_Ioi ht₀p.le, lintegral_union measurableSet_Ioi
      (Ioc_disjoint_Ioi le_rfl)]
    have e1 : ∀ τ ∈ Ioc (0 : ℝ) t₀, SS μ τ * (vv μ τ * (if T < s + τ then 1 else 0) +
        wt T (s + τ) * (vv μ τ ^ 2 + qq μ τ / 2)) =
        Real.exp (τ - t₀) * (SS μ τ * (vv μ τ ^ 2 + qq μ τ / 2)) := by
      intro τ hτ
      have h1 : ¬ T < s + τ := by simp only [mem_Ioc] at hτ; linarith
      have h2 : wt T (s + τ) = Real.exp (τ - t₀) := by
        unfold wt; rw [max_eq_left (by simp only [mem_Ioc] at hτ; linarith)]
        congr 1; ring
      rw [if_neg h1, h2]; ring
    have e2 : ∀ τ ∈ Ioi t₀, SS μ τ * (vv μ τ * (if T < s + τ then 1 else 0) +
        wt T (s + τ) * (vv μ τ ^ 2 + qq μ τ / 2)) =
        SS μ τ * (vv μ τ + vv μ τ ^ 2 + qq μ τ / 2) := by
      intro τ hτ
      have h1 : T < s + τ := by simp only [mem_Ioi] at hτ; linarith
      have h2 : wt T (s + τ) = 1 := by
        unfold wt; rw [max_eq_right (by linarith), neg_zero, Real.exp_zero]
      rw [if_pos h1, h2]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioc (fun τ hτ => congrArg ENNReal.ofReal (e1 τ hτ)),
      setLIntegral_congr_fun measurableSet_Ioi (fun τ hτ => congrArg ENNReal.ofReal (e2 τ hτ)),
      lint_weighted μ hμ t₀ ht₀p hv, lint_main μ hμ t₀ ht₀p.le hv]
    have hnn1 : 0 ≤ SS μ t₀ * vv μ t₀ := mul_nonneg (SS_pos μ t₀).le (hv t₀ ht₀p)
    have hnn2 : 0 ≤ Real.exp (-t₀) * vv μ 0 - SS μ t₀ * vv μ t₀ := by
      rw [← (int_weighted μ hμ t₀ ht₀p).2]
      apply intervalIntegral.integral_nonneg ht₀p.le
      intro τ hτ
      have h1 := hv τ
      have h2 := qq_nonneg μ τ
      have h3 : 0 ≤ vv μ τ ^ 2 := sq_nonneg _
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (SS_pos μ τ).le (by positivity))
    rw [← ENNReal.ofReal_add hnn2 hnn1]
    apply le_of_eq
    congr 1
    unfold wt
    rw [max_eq_left (by linarith)]
    ring

end S19A


namespace S19D

open LossyGBS S13A S19A S19B S19C MeasureTheory Set
open scoped ENNReal

variable {M N : ℕ}

section
variable (r : ℝ) (hr : 0 < r) (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) (η : ℝ)
  (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
include hr hV hη0 hη1

/-- Weighted finite-horizon click count is bounded by the potential. -/
lemma weighted_le (L : ℕ) : ∀ (K : Cov M) (t s : ℝ), Reachable (initialCov r η V) K t →
    ∑ l ∈ Finset.range (L + 1), (l : ℝ≥0∞) * Tot l K s univ ≤ ENNReal.ofReal (K.trace / 2) := by
  induction L with
  | zero => intro K t s hK; simp
  | succ L ih =>
    intro K t s hK
    obtain ⟨μ, hμ, hsurv, hstop, hsum, hv, htr, hbd⟩ :=
      class_analytic r hr V hV η hη0 hη1 K t hK
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ]
    calc ∑ l ∈ Finset.range (L + 1), ((l : ℝ≥0∞) + 1) * Tot (l + 1) K s univ
        ≤ ∑ l ∈ Finset.range (L + 1), ((l : ℝ≥0∞) + 1) * ∑ i, ∫⁻ τ in Ioi 0, Gd K i τ *
            Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ :=
          Finset.sum_le_sum fun l _ => by gcongr; exact Tot_succ_le l K s univ
      _ = ∑ i, ∑ l ∈ Finset.range (L + 1), ∫⁻ τ in Ioi 0, ((l : ℝ≥0∞) + 1) * (Gd K i τ *
            Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          rw [lintegral_const_mul' _ _ (by simp)]
      _ ≤ ∑ i, ∫⁻ τ in Ioi 0, ∑ l ∈ Finset.range (L + 1), ((l : ℝ≥0∞) + 1) * (Gd K i τ *
            Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ) :=
          Finset.sum_le_sum fun i _ => sum_lintegral_le _ _ _
      _ ≤ ∑ i, ∫⁻ τ in Ioi 0, Gd K i τ *
            (1 + ENNReal.ofReal ((reset (LossyGBS.flow τ K) i).trace / 2)) := by
          refine Finset.sum_le_sum fun i _ => setLIntegral_mono' measurableSet_Ioi fun τ hτ => ?_
          have hK' := class_step r hr V hV η hη0 hη1 K t hK τ (le_of_lt hτ) i
          have h1 := ih _ _ (s + τ) hK'
          have h2 := mass_le r hr V hV η hη0 hη1 L _ _ (s + τ) hK'
          have e : ∑ l ∈ Finset.range (L + 1), ((l : ℝ≥0∞) + 1) * (Gd K i τ *
              Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ) = Gd K i τ *
              (∑ l ∈ Finset.range (L + 1), (l : ℝ≥0∞) *
                Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ +
              ∑ l ∈ Finset.range (L + 1), Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [e]
          refine mul_le_mul' le_rfl ?_
          calc _ ≤ ENNReal.ofReal ((reset (LossyGBS.flow τ K) i).trace / 2) + 1 :=
                add_le_add h1 h2
            _ = _ := add_comm _ _
      _ ≤ ∫⁻ τ in Ioi 0, ∑ i, Gd K i τ *
            (1 + ENNReal.ofReal ((reset (LossyGBS.flow τ K) i).trace / 2)) :=
          sum_lintegral_le _ _ _
      _ ≤ ∫⁻ τ in Ioi 0, ENNReal.ofReal (SS μ τ * (vv μ τ + vv μ τ ^ 2 + qq μ τ / 2)) :=
          setLIntegral_mono' measurableSet_Ioi fun τ hτ =>
            sumG_bracket r hr V hV η hη0 hη1 K t hK μ hsurv hbd τ (le_of_lt hτ)
      _ = ENNReal.ofReal (K.trace / 2) := by
          rw [lint_main μ hμ 0 le_rfl fun τ hτ => hv τ hτ.le, SS_zero, one_mul, htr]

lemma late_point (K : Cov M) (t : ℝ) (hK : Reachable (initialCov r η V) K t)
    (μ : Quad M → ℝ) (hsurv : ∀ τ, 0 ≤ τ → survival K τ = SS μ τ)
    (hsum : ∀ τ, 0 ≤ τ → ∑ i, rate (LossyGBS.flow τ K) i = vv μ τ)
    (hbd : ∀ τ, 0 ≤ τ → ∑ i, rate (LossyGBS.flow τ K) i *
      (1 + (reset (LossyGBS.flow τ K) i).trace / 2) ≤ vv μ τ + vv μ τ ^ 2 + qq μ τ / 2)
    (τ : ℝ) (hτ : 0 ≤ τ) (ind w : ℝ) (hind : 0 ≤ ind) (hw : 0 ≤ w) :
    ∑ i, Gd K i τ * ENNReal.ofReal (ind + (reset (LossyGBS.flow τ K) i).trace / 2 * w) ≤
      ENNReal.ofReal (SS μ τ * (vv μ τ * ind + w * (vv μ τ ^ 2 + qq μ τ / 2))) := by
  have hrate := fun i => class_rate r hr V hV η hη0 hη1 _ _ (Reachable.flow τ hK hτ) i
  have htr := fun i => trace_half_nonneg r hr V hV η hη0 hη1 _ _
    (class_step r hr V hV η hη0 hη1 K t hK τ hτ i)
  have hS := SS_pos μ τ
  unfold Gd
  have e : ∀ i, ENNReal.ofReal (survival K τ * rate (LossyGBS.flow τ K) i) *
      ENNReal.ofReal (ind + (reset (LossyGBS.flow τ K) i).trace / 2 * w) =
      ENNReal.ofReal (SS μ τ * (rate (LossyGBS.flow τ K) i *
        (ind + (reset (LossyGBS.flow τ K) i).trace / 2 * w))) := by
    intro i
    rw [hsurv τ hτ, ← ENNReal.ofReal_mul (mul_nonneg hS.le (hrate i))]
    congr 1; ring
  simp only [e]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin M)), 0 ≤ SS μ τ * (rate (LossyGBS.flow τ K) i *
      (ind + (reset (LossyGBS.flow τ K) i).trace / 2 * w)) := fun i _ =>
    mul_nonneg hS.le (mul_nonneg (hrate i) (add_nonneg hind (mul_nonneg (htr i) hw)))
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hS.le
  have h1 := hbd τ hτ
  have h2 := hsum τ hτ
  have e2 : ∑ i, rate (LossyGBS.flow τ K) i * (ind + (reset (LossyGBS.flow τ K) i).trace / 2 * w)
      = ind * ∑ i, rate (LossyGBS.flow τ K) i +
        w * ∑ i, rate (LossyGBS.flow τ K) i * ((reset (LossyGBS.flow τ K) i).trace / 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, rate (LossyGBS.flow τ K) i * (1 + (reset (LossyGBS.flow τ K) i).trace / 2) =
      ∑ i, rate (LossyGBS.flow τ K) i +
        ∑ i, rate (LossyGBS.flow τ K) i * ((reset (LossyGBS.flow τ K) i).trace / 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2, h2]
  rw [e3, h2] at h1
  have h3 : ∑ i, rate (LossyGBS.flow τ K) i * ((reset (LossyGBS.flow τ K) i).trace / 2) ≤
      vv μ τ ^ 2 + qq μ τ / 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hw]

/-- Late clicks are bounded by the decayed potential. -/
lemma late_le (T : ℝ) (L : ℕ) : ∀ (K : Cov M) (t s : ℝ), Reachable (initialCov r η V) K t →
    ∑ l ∈ Finset.range L, Tot (l + 1) K s (Ioi T) ≤ ENNReal.ofReal (K.trace / 2 * wt T s) := by
  induction L with
  | zero => intro K t s hK; simp
  | succ L ih =>
    intro K t s hK
    obtain ⟨μ, hμ, hsurv, hstop, hsum, hv, htr, hbd⟩ :=
      class_analytic r hr V hV η hη0 hη1 K t hK
    calc ∑ l ∈ Finset.range (L + 1), Tot (l + 1) K s (Ioi T)
        ≤ ∑ l ∈ Finset.range (L + 1), ∑ i, ∫⁻ τ in Ioi 0, Gd K i τ *
            Tot l (reset (LossyGBS.flow τ K) i) (s + τ) (Ioi T) :=
          Finset.sum_le_sum fun l _ => Tot_succ_le l K s (Ioi T)
      _ = ∑ i, ∑ l ∈ Finset.range (L + 1), ∫⁻ τ in Ioi 0, Gd K i τ *
            Tot l (reset (LossyGBS.flow τ K) i) (s + τ) (Ioi T) := Finset.sum_comm
      _ ≤ ∑ i, ∫⁻ τ in Ioi 0, ∑ l ∈ Finset.range (L + 1), Gd K i τ *
            Tot l (reset (LossyGBS.flow τ K) i) (s + τ) (Ioi T) :=
          Finset.sum_le_sum fun i _ => sum_lintegral_le _ _ _
      _ ≤ ∑ i, ∫⁻ τ in Ioi 0, Gd K i τ * ENNReal.ofReal ((if T < s + τ then 1 else 0) +
            (reset (LossyGBS.flow τ K) i).trace / 2 * wt T (s + τ)) := by
          refine Finset.sum_le_sum fun i _ => setLIntegral_mono' measurableSet_Ioi fun τ hτ => ?_
          have hK' := class_step r hr V hV η hη0 hη1 K t hK τ (le_of_lt hτ) i
          have h1 := ih _ _ (s + τ) hK'
          rw [← Finset.mul_sum, Finset.sum_range_succ']
          refine mul_le_mul' le_rfl ?_
          obtain ⟨μ', hμ', -, hstop', -, hv', -, -⟩ :=
            class_analytic r hr V hV η hη0 hη1 _ _ hK'
          have hS' := Sinf_le_one r hr V hV η hη0 hη1 μ' hμ' fun τ hτ => hv' τ hτ.le
          have hT0 : Tot 0 (reset (LossyGBS.flow τ K) i) (s + τ) (Ioi T) ≤
              ENNReal.ofReal (if T < s + τ then 1 else 0) := by
            rw [Tot_zero, hstop']
            by_cases h : T < s + τ
            · rw [Set.indicator_of_mem (show s + τ ∈ Ioi T from h), if_pos h]
              exact ENNReal.ofReal_le_ofReal hS'.2
            · rw [Set.indicator_of_notMem (show s + τ ∉ Ioi T from h), if_neg h]
              simp
          have hw : 0 ≤ wt T (s + τ) := (Real.exp_pos _).le
          have htr' := trace_half_nonneg r hr V hV η hη0 hη1 _ _ hK'
          rw [ENNReal.ofReal_add (by split_ifs <;> norm_num) (mul_nonneg htr' hw)]
          calc _ ≤ ENNReal.ofReal ((reset (LossyGBS.flow τ K) i).trace / 2 * wt T (s + τ)) +
                ENNReal.ofReal (if T < s + τ then 1 else 0) := add_le_add h1 hT0
            _ = _ := add_comm _ _
      _ ≤ ∫⁻ τ in Ioi 0, ∑ i, Gd K i τ * ENNReal.ofReal ((if T < s + τ then 1 else 0) +
            (reset (LossyGBS.flow τ K) i).trace / 2 * wt T (s + τ)) :=
          sum_lintegral_le _ _ _
      _ ≤ ∫⁻ τ in Ioi 0, ENNReal.ofReal (SS μ τ * (vv μ τ * (if T < s + τ then 1 else 0) +
            wt T (s + τ) * (vv μ τ ^ 2 + qq μ τ / 2))) :=
          setLIntegral_mono' measurableSet_Ioi fun τ hτ =>
            late_point r hr V hV η hη0 hη1 K t hK μ hsurv hsum hbd τ (le_of_lt hτ) _ _
              (by split_ifs <;> norm_num) (Real.exp_pos _).le
      _ ≤ ENNReal.ofReal (vv μ 0 * wt T s) := late_int μ hμ (fun τ hτ => hv τ hτ.le) T s
      _ = ENNReal.ofReal (K.trace / 2 * wt T s) := by rw [htr]

end

end S19D


namespace S19E

open LossyGBS MeasureTheory Matrix

variable {M : ℕ}

/-- Entrywise measurability of a matrix-valued map. -/
def EM {X : Type*} [MeasurableSpace X] (γ : X → Cov M) : Prop :=
  ∀ a b, Measurable fun x => γ x a b

section
variable {X : Type*} [MeasurableSpace X]

lemma EM_const (A : Cov M) : EM (fun _ : X => A) := fun _ _ => measurable_const

lemma EM_add {γ δ : X → Cov M} (hγ : EM γ) (hδ : EM δ) : EM fun x => γ x + δ x :=
  fun a b => (hγ a b).add (hδ a b)

lemma EM_smul {γ : X → Cov M} {c : X → ℝ} (hc : Measurable c) (hγ : EM γ) :
    EM fun x => c x • γ x := fun a b => hc.mul (hγ a b)

lemma EM_mul {γ δ : X → Cov M} (hγ : EM γ) (hδ : EM δ) : EM fun x => γ x * δ x := by
  intro a b
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun c _ => (hγ a c).mul (hδ c b)

lemma meas_det {γ : X → Cov M} (hγ : EM γ) : Measurable fun x => (γ x).det := by
  simp only [Matrix.det_apply]
  refine Finset.measurable_sum _ fun σ _ => ?_
  have : Measurable fun x => ∏ i, γ x (σ i) i :=
    Finset.measurable_prod _ fun i _ => hγ (σ i) i
  simp only [Units.smul_def, zsmul_eq_mul]
  exact measurable_const.mul this

lemma meas_trace {γ : X → Cov M} (hγ : EM γ) : Measurable fun x => (γ x).trace := by
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.measurable_sum _ fun a _ => hγ a a

lemma EM_updateRow {γ : X → Cov M} (hγ : EM γ) (j : Quad M) (v : Quad M → ℝ) :
    EM fun x => (γ x).updateRow j v := by
  intro a b
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact measurable_const
  · exact hγ a b

lemma EM_inv {γ : X → Cov M} (hγ : EM γ) : EM fun x => (γ x)⁻¹ := by
  intro a b
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply,
    Ring.inverse_eq_inv']
  exact (meas_det hγ).inv.mul (meas_det (EM_updateRow hγ b (Pi.single a 1)))

end

section
variable {X : Type*} [MeasurableSpace X] {γ : X → Cov M} {τ : X → ℝ}

lemma EM_flow (hγ : EM γ) (hτ : Measurable τ) : EM fun x => LossyGBS.flow (τ x) (γ x) := by
  unfold LossyGBS.flow
  have hc : Measurable fun x => 1 - Real.exp (-τ x) := measurable_const.sub
    (Real.measurable_exp.comp hτ.neg)
  refine EM_smul (Real.measurable_exp.comp hτ.neg) (EM_mul hγ (EM_inv (EM_add (EM_const 1)
    (EM_smul hc hγ))))

lemma meas_rate (hγ : EM γ) (i : Fin M) : Measurable fun x => rate (γ x) i := by
  unfold rate
  exact (meas_trace (EM_mul (EM_const _) hγ)).div_const 2

lemma EM_reset (hγ : EM γ) (i : Fin M) : EM fun x => reset (γ x) i := by
  unfold reset jump
  exact EM_add hγ (EM_smul (meas_rate hγ i).inv (EM_mul (EM_mul hγ (EM_const _)) hγ))

lemma meas_survival (hγ : EM γ) (hτ : Measurable τ) :
    Measurable fun x => survival (γ x) (τ x) := by
  unfold survival
  have hc : Measurable fun x => 1 - Real.exp (-τ x) := measurable_const.sub
    (Real.measurable_exp.comp hτ.neg)
  exact (meas_det (EM_add (EM_const 1) (EM_smul hc hγ))).pow_const _

lemma meas_stop (hγ : EM γ) : Measurable fun x => stopProb (γ x) := by
  unfold stopProb
  exact (meas_det (EM_add (EM_const 1) hγ)).pow_const _

end

lemma meas_joint (L : ℕ) : ∀ {X : Type} [MeasurableSpace X] (γ : X → Cov M) (σ : X → ℝ)
    (n : Fin M → ℕ), EM γ → Measurable σ →
    Measurable fun x => samplerJoint L (γ x) (σ x) Set.univ n := by
  induction L with
  | zero =>
    intro X _ γ σ n hγ hσ
    simp only [samplerJoint, Set.indicator_univ]
    split_ifs
    · exact ENNReal.measurable_ofReal.comp (meas_stop hγ)
    · exact measurable_const
  | succ L ih =>
    intro X _ γ σ n hγ hσ
    simp only [samplerJoint]
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · have hγ' : EM fun p : X × ℝ => reset (LossyGBS.flow p.2 (γ p.1)) i :=
        EM_reset (EM_flow (fun a b => (hγ a b).comp measurable_fst) measurable_snd) i
      have hσ' : Measurable fun p : X × ℝ => σ p.1 + p.2 :=
        (hσ.comp measurable_fst).add measurable_snd
      have h1 := ih (X := X × ℝ) _ _ (n - Pi.single i 1) hγ' hσ'
      have h2 : Measurable fun p : X × ℝ => ENNReal.ofReal (survival (γ p.1) p.2 *
          rate (LossyGBS.flow p.2 (γ p.1)) i) :=
        ENNReal.measurable_ofReal.comp ((meas_survival (fun a b => (hγ a b).comp measurable_fst)
          measurable_snd).mul (meas_rate (EM_flow (fun a b => (hγ a b).comp measurable_fst)
            measurable_snd) i))
      exact (h2.mul h1).lintegral_prod_right'
    · exact measurable_const

end S19E


namespace S19D

open LossyGBS S13A S19A S19B S19C S19E MeasureTheory Set
open scoped ENNReal

variable {M N : ℕ}

lemma meas_Gd (K : Cov M) (i : Fin M) : Measurable (Gd K i) := by
  unfold Gd
  exact ENNReal.measurable_ofReal.comp ((meas_survival (γ := fun _ : ℝ => K) (EM_const K)
    measurable_id).mul (meas_rate (EM_flow (EM_const K) measurable_id) i))

lemma meas_term (L : ℕ) (K : Cov M) (s : ℝ) (i : Fin M) (m : Fin M → ℕ) :
    Measurable fun t => samplerJoint L (reset (LossyGBS.flow t K) i) (s + t) univ m :=
  meas_joint L (X := ℝ) (fun t => reset (LossyGBS.flow t K) i) (fun t => s + t) m
    (EM_reset (EM_flow (EM_const K) measurable_id) i) (measurable_const.add measurable_id)

lemma meas_Tot (L : ℕ) (K : Cov M) (s : ℝ) (i : Fin M) :
    Measurable fun t => Tot L (reset (LossyGBS.flow t K) i) (s + t) univ := by
  unfold Tot; exact Measurable.ennreal_tsum fun m => meas_term L K s i m

lemma Tot_succ_eq (L : ℕ) (K : Cov M) (s : ℝ) :
    Tot (L + 1) K s univ = ∑ i, ∫⁻ t in Ioi 0, Gd K i t *
      Tot L (reset (LossyGBS.flow t K) i) (s + t) univ := by
  unfold Tot
  simp only [samplerJoint]
  rw [Summable.tsum_finsetSum fun i _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reindex i (fun m => ∫⁻ t in Ioi 0, ENNReal.ofReal (survival K t *
    rate (LossyGBS.flow t K) i) * samplerJoint L (reset (LossyGBS.flow t K) i) (s + t) univ m)]
  have h := lintegral_tsum (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun m t => Gd K i t * samplerJoint L (reset (LossyGBS.flow t K) i) (s + t) univ m)
    (fun m => ((meas_Gd K i).mul (meas_term L K s i m)).aemeasurable)
  calc ∑' m, ∫⁻ t in Ioi 0, ENNReal.ofReal (survival K t * rate (LossyGBS.flow t K) i) *
        samplerJoint L (reset (LossyGBS.flow t K) i) (s + t) univ m
      = ∑' m, ∫⁻ t in Ioi 0, Gd K i t *
        samplerJoint L (reset (LossyGBS.flow t K) i) (s + t) univ m := rfl
    _ = ∫⁻ t in Ioi 0, ∑' m, Gd K i t *
        samplerJoint L (reset (LossyGBS.flow t K) i) (s + t) univ m := h.symm
    _ = _ := lintegral_congr fun t => ENNReal.tsum_mul_left

/-- Probability of more than `L` clicks, defined by the recursion. -/
noncomputable def Dd : ℕ → Cov M → ℝ≥0∞
  | 0, K => ∑ i, ∫⁻ t in Ioi 0, Gd K i t
  | L + 1, K => ∑ i, ∫⁻ t in Ioi 0, Gd K i t * Dd L (reset (LossyGBS.flow t K) i)

section
variable (r : ℝ) (hr : 0 < r) (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) (η : ℝ)
  (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
include hr hV hη0 hη1

lemma Dd_zero_eq (K : Cov M) (t : ℝ) (hK : Reachable (initialCov r η V) K t) :
    ∃ μ : Quad M → ℝ, stopProb K = Sinf μ ∧ 0 ≤ Sinf μ ∧ Sinf μ ≤ 1 ∧
      Dd 0 K = ENNReal.ofReal (1 - Sinf μ) := by
  obtain ⟨μ, hμ, hsurv, hstop, hsum, hv, htr, hbd⟩ := class_analytic r hr V hV η hη0 hη1 K t hK
  have hS := Sinf_le_one r hr V hV η hη0 hη1 μ hμ fun τ hτ => hv τ hτ.le
  refine ⟨μ, hstop, hS.1, hS.2, ?_⟩
  simp only [Dd]
  rw [← lintegral_finsetSum _ fun i _ => meas_Gd K i,
    ← lint_Sv μ hμ fun τ hτ => hv τ hτ.le]
  refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
  exact sumG r hr V hV η hη0 hη1 K t hK μ hsurv hsum τ (le_of_lt hτ)

lemma mass_eq (L : ℕ) : ∀ (K : Cov M) (t s : ℝ), Reachable (initialCov r η V) K t →
    ∑ l ∈ Finset.range (L + 1), Tot l K s univ + Dd L K = 1 := by
  induction L with
  | zero =>
    intro K t s hK
    obtain ⟨μ, hstop, h0, h1, hD⟩ := Dd_zero_eq r hr V hV η hη0 hη1 K t hK
    rw [Finset.sum_range_one, Tot_zero, Set.indicator_of_mem (Set.mem_univ _), hstop, hD,
      ← ENNReal.ofReal_add h0 (by linarith)]
    simp
  | succ L ih =>
    intro K t s hK
    obtain ⟨μ, hstop, h0, h1, hD⟩ := Dd_zero_eq r hr V hV η hη0 hη1 K t hK
    rw [Finset.sum_range_succ']
    have hT : ∑ l ∈ Finset.range (L + 1), Tot (l + 1) K s univ =
        ∑ i, ∫⁻ τ in Ioi 0, Gd K i τ * ∑ l ∈ Finset.range (L + 1),
          Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ := by
      simp only [Tot_succ_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := lintegral_finsetSum (μ := volume.restrict (Ioi (0 : ℝ))) (Finset.range (L + 1))
        (f := fun l τ => Gd K i τ * Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ)
        (fun l _ => (meas_Gd K i).mul (meas_Tot l K s i))
      rw [← h]
      refine lintegral_congr fun τ => ?_
      rw [Finset.mul_sum]
    have hDd : Dd (L + 1) K = ∑ i, ∫⁻ τ in Ioi 0, Gd K i τ *
        Dd L (reset (LossyGBS.flow τ K) i) := rfl
    have hcomb : (∑ i, ∫⁻ τ in Ioi 0, Gd K i τ * ∑ l ∈ Finset.range (L + 1),
          Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ) +
        (∑ i, ∫⁻ τ in Ioi 0, Gd K i τ * Dd L (reset (LossyGBS.flow τ K) i)) = Dd 0 K := by
      rw [← Finset.sum_add_distrib]
      simp only [Dd]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := lintegral_add_left (μ := volume.restrict (Ioi (0 : ℝ)))
        (f := fun τ => Gd K i τ * ∑ l ∈ Finset.range (L + 1),
          Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ)
        ((meas_Gd K i).mul (Finset.measurable_sum _ fun l _ => meas_Tot l K s i))
        (fun τ => Gd K i τ * Dd L (reset (LossyGBS.flow τ K) i))
      rw [← h]
      refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
      rw [← mul_add, ih _ _ (s + τ) (class_step r hr V hV η hη0 hη1 K t hK τ (le_of_lt hτ) i),
        mul_one]
    calc ∑ l ∈ Finset.range (L + 1), Tot (l + 1) K s univ + Tot 0 K s univ + Dd (L + 1) K
        = Tot 0 K s univ + ((∑ i, ∫⁻ τ in Ioi 0, Gd K i τ * ∑ l ∈ Finset.range (L + 1),
            Tot l (reset (LossyGBS.flow τ K) i) (s + τ) univ) +
          (∑ i, ∫⁻ τ in Ioi 0, Gd K i τ * Dd L (reset (LossyGBS.flow τ K) i))) := by
          rw [hT, hDd]; ring
      _ = 1 := by
          rw [hcomb, Tot_zero, Set.indicator_of_mem (Set.mem_univ _), hstop, hD,
            ← ENNReal.ofReal_add h0 (by linarith)]
          simp

lemma Dd_sum_le (L : ℕ) : ∀ (K : Cov M) (t : ℝ), Reachable (initialCov r η V) K t →
    ∑ l ∈ Finset.range L, Dd l K ≤ ENNReal.ofReal (K.trace / 2) := by
  induction L with
  | zero => intro K t hK; simp
  | succ L ih =>
    intro K t hK
    obtain ⟨μ, hμ, hsurv, hstop, hsum, hv, htr, hbd⟩ :=
      class_analytic r hr V hV η hη0 hη1 K t hK
    rw [Finset.sum_range_succ']
    calc ∑ l ∈ Finset.range L, Dd (l + 1) K + Dd 0 K
        = (∑ i, ∑ l ∈ Finset.range L, ∫⁻ τ in Ioi 0, Gd K i τ *
            Dd l (reset (LossyGBS.flow τ K) i)) + (∑ i, ∫⁻ τ in Ioi 0, Gd K i τ) := by
          simp only [Dd]; rw [Finset.sum_comm]
      _ ≤ (∑ i, ∫⁻ τ in Ioi 0, Gd K i τ * ∑ l ∈ Finset.range L,
            Dd l (reset (LossyGBS.flow τ K) i)) + (∑ i, ∫⁻ τ in Ioi 0, Gd K i τ) := by
          gcongr with i
          refine (sum_lintegral_le _ _ _).trans (le_of_eq ?_)
          refine lintegral_congr fun τ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ i, ∫⁻ τ in Ioi 0, Gd K i τ *
            (1 + ENNReal.ofReal ((reset (LossyGBS.flow τ K) i).trace / 2)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          refine (le_lintegral_add _ _).trans ?_
          refine setLIntegral_mono' measurableSet_Ioi fun τ hτ => ?_
          have hK' := class_step r hr V hV η hη0 hη1 K t hK τ (le_of_lt hτ) i
          have h1 := ih _ _ hK'
          calc Gd K i τ * ∑ l ∈ Finset.range L, Dd l (reset (LossyGBS.flow τ K) i) + Gd K i τ
              = Gd K i τ * (1 + ∑ l ∈ Finset.range L, Dd l (reset (LossyGBS.flow τ K) i)) := by
                ring
            _ ≤ _ := mul_le_mul' le_rfl (add_le_add le_rfl h1)
      _ ≤ ∫⁻ τ in Ioi 0, ∑ i, Gd K i τ *
            (1 + ENNReal.ofReal ((reset (LossyGBS.flow τ K) i).trace / 2)) :=
          sum_lintegral_le _ _ _
      _ ≤ ∫⁻ τ in Ioi 0, ENNReal.ofReal (SS μ τ * (vv μ τ + vv μ τ ^ 2 + qq μ τ / 2)) :=
          setLIntegral_mono' measurableSet_Ioi fun τ hτ =>
            sumG_bracket r hr V hV η hη0 hη1 K t hK μ hsurv hbd τ (le_of_lt hτ)
      _ = ENNReal.ofReal (K.trace / 2) := by
          rw [lint_main μ hμ 0 le_rfl fun τ hτ => hv τ hτ.le, SS_zero, one_mul, htr]

end

end S19D


namespace S19D

open LossyGBS S13A S19A S19B S19C S19E MeasureTheory Set Filter Topology
open scoped ENNReal

variable {M N : ℕ}

lemma reorg (f : ℕ → ℝ≥0∞) (K : Cov M) (s : ℝ) (A : Set ℝ) :
    ∑' n : Fin M → ℕ, f (clickCount n) * samplerJoint (clickCount n) K s A n =
      ∑' l : ℕ, f l * Tot l K s A := by
  have h : ∀ n : Fin M → ℕ, f (clickCount n) * samplerJoint (clickCount n) K s A n =
      ∑' l : ℕ, f l * samplerJoint l K s A n := by
    intro n
    rw [tsum_eq_single (clickCount n)]
    intro l hl
    rw [joint_zero_of_ne l K s A n (Ne.symm hl), mul_zero]
  simp only [h]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun l => ?_
  unfold Tot
  rw [ENNReal.tsum_mul_left]

lemma trace_K0 (r η : ℝ) (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) :
    (initialCov r η V).trace / 2 = N * η * n0 r := by
  unfold initialCov
  rw [Matrix.trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, OtO V hV, Matrix.one_mul]
  unfold squeezeDiag
  rw [Matrix.trace_diagonal, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, smul_eq_mul]
  have : pr r - dr r = 2 * n0 r := by unfold pr dr; ring
  linear_combination (η * N / 2) * this

end S19D

open S19D S19C S19A LossyGBS MeasureTheory Set Filter Topology in
open scoped ENNReal in
/-- **Eq. (S19)** (click count, tails and termination). -/
theorem solution (r : ℝ) (hr : 0 < r) (N M : ℕ) (hNM : N ≤ M) (V : Matrix (Fin M) (Fin N) ℂ)
    (hV : IsIsometry V) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    samplerMass (initialCov r η V) = 1 ∧
    expectedClicks (initialCov r η V) ≤ ENNReal.ofReal (N * η * n0 r) ∧
    (∀ k : ℝ, 0 < k →
      clicksExceedProb (initialCov r η V) k ≤ ENNReal.ofReal (N * η * n0 r / k)) ∧
    ∀ T : ℝ, lateClickProb (initialCov r η V) T ≤
      ENNReal.ofReal (N * η * n0 r * Real.exp (-T)) := by
  set K₀ := initialCov r η V with hK₀
  have hK : Reachable K₀ K₀ 0 := Reachable.init
  have htr := trace_K0 r η V hV
  have hV0 : 0 ≤ (N : ℝ) * η * n0 r := by
    have := S13D.n0_pos r hr; positivity
  -- mass
  have hmass : samplerMass K₀ = ∑' l : ℕ, Tot l K₀ 0 univ := by
    have := reorg (fun _ => (1 : ℝ≥0∞)) K₀ 0 univ
    simp only [one_mul] at this
    exact this
  have hexp : expectedClicks K₀ = ∑' l : ℕ, (l : ℝ≥0∞) * Tot l K₀ 0 univ := by
    have := reorg (fun l => (l : ℝ≥0∞)) K₀ 0 univ
    exact this
  have hE : expectedClicks K₀ ≤ ENNReal.ofReal (N * η * n0 r) := by
    rw [hexp, ← htr]
    refine ENNReal.tsum_le_of_sum_range_le fun L => ?_
    rcases L with _ | L
    · simp
    · exact weighted_le r hr V hV η hη0 hη1 L K₀ 0 0 hK
  refine ⟨?_, hE, ?_, ?_⟩
  · rw [hmass]
    apply le_antisymm
    · refine ENNReal.tsum_le_of_sum_range_le fun L => ?_
      rcases L with _ | L
      · simp
      · exact mass_le r hr V hV η hη0 hη1 L K₀ 0 0 hK
    · have hDsum : ∑' l, Dd l K₀ ≠ ⊤ := by
        refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (ENNReal.tsum_le_of_sum_range_le fun L => Dd_sum_le r hr V hV η hη0 hη1 L K₀ 0 hK)
      have hDlim := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hDsum
      have hle : ∀ L, (1 : ℝ≥0∞) ≤ ∑' l, Tot l K₀ 0 univ + Dd L K₀ := by
        intro L
        rw [← mass_eq r hr V hV η hη0 hη1 L K₀ 0 0 hK]
        exact add_le_add (ENNReal.sum_le_tsum _) le_rfl
      have hlim : Tendsto (fun L => ∑' l, Tot l K₀ 0 univ + Dd L K₀) atTop
          (𝓝 (∑' l, Tot l K₀ 0 univ + 0)) := tendsto_const_nhds.add hDlim
      rw [add_zero] at hlim
      exact ge_of_tendsto' hlim hle
  · intro k hk
    calc clicksExceedProb K₀ k
        ≤ ∑' n : Fin M → ℕ, ENNReal.ofReal (1 / k) * ((clickCount n : ℝ≥0∞) * samplerLaw K₀ n) := by
          unfold clicksExceedProb
          refine ENNReal.tsum_le_tsum fun n => ?_
          split_ifs with h
          · rw [← mul_assoc]
            conv_lhs => rw [← one_mul (samplerLaw K₀ n)]
            refine mul_le_mul' ?_ le_rfl
            rw [show (clickCount n : ℝ≥0∞) = ENNReal.ofReal (clickCount n) by simp,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hk, one_mul]
            exact h.le
          · exact zero_le
      _ = ENNReal.ofReal (1 / k) * expectedClicks K₀ := by
          rw [ENNReal.tsum_mul_left]; rfl
      _ ≤ ENNReal.ofReal (1 / k) * ENNReal.ofReal (N * η * n0 r) := mul_le_mul' le_rfl hE
      _ = ENNReal.ofReal (N * η * n0 r / k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · intro T
    have hlate : lateClickProb K₀ T = ∑' l : ℕ, Tot (l + 1) K₀ 0 (Ioi T) := by
      have h1 : lateClickProb K₀ T = ∑' n : Fin M → ℕ,
          (if clickCount n = 0 then 0 else 1) * samplerJoint (clickCount n) K₀ 0 (Ioi T) n := by
        unfold lateClickProb
        refine tsum_congr fun n => ?_
        have hiff : n = 0 ↔ clickCount n = 0 := by
          unfold clickCount
          rw [Finset.sum_eq_zero_iff]
          constructor
          · intro h i _; rw [h]; rfl
          · intro h; funext i; exact h i (Finset.mem_univ i)
        by_cases h0 : n = 0
        · rw [if_pos h0, if_pos (hiff.mp h0), zero_mul]
        · rw [if_neg h0, if_neg (fun h => h0 (hiff.mpr h)), one_mul]
      have h2 := reorg (fun l => if l = 0 then (0 : ENNReal) else 1) K₀ 0 (Ioi T)
      rw [h1, h2]
      have h3 := tsum_eq_zero_add' (f := fun l : ℕ =>
        (if l = 0 then (0 : ENNReal) else 1) * Tot l K₀ 0 (Ioi T)) ENNReal.summable
      rw [h3]
      simp only [if_pos rfl, zero_mul, zero_add, Nat.succ_ne_zero, if_false, one_mul,
        ↓reduceIte]
    rw [hlate]
    calc ∑' l : ℕ, Tot (l + 1) K₀ 0 (Ioi T)
        ≤ ENNReal.ofReal (K₀.trace / 2 * wt T 0) :=
          ENNReal.tsum_le_of_sum_range_le fun L => late_le r hr V hV η hη0 hη1 T L K₀ 0 0 hK
      _ ≤ ENNReal.ofReal (N * η * n0 r * Real.exp (-T)) := by
          rw [htr]
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_left _ hV0
          unfold wt
          apply Real.exp_le_exp.mpr
          have := le_max_left (T - 0) 0
          linarith
