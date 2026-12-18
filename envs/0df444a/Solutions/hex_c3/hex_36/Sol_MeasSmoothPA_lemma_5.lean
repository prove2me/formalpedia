-- Prove2me | solution 1 for MeasSmoothPA.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:31:26.20416+00:00
-- url     : https://prove2.me/submissions/ab9d28ed-c246-4c7d-af4d-4d889211e80c

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures

open Matrix
open scoped Kronecker ComplexOrder ENNReal

open MeasSmoothPA

namespace TN

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean norm of a vector -/
noncomputable def vn {κ : Type*} [Fintype κ] (v : κ → ℂ) : ℝ := ‖(EuclideanSpace.equiv κ ℂ).symm v‖

theorem vn_nonneg {κ : Type*} [Fintype κ] (v : κ → ℂ) : 0 ≤ vn v := norm_nonneg _

theorem vn_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (A : Matrix κ μ ℂ) (v : μ → ℂ) :
    vn (A *ᵥ v) ≤ ‖A‖ * vn v :=
  Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv μ ℂ).symm v)

theorem dot_self {κ : Type*} [Fintype κ] (v : κ → ℂ) : star v ⬝ᵥ v = ((vn v ^ 2 : ℝ) : ℂ) := by
  unfold vn
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Complex.conj_mul']

theorem norm_dot_le {κ : Type*} [Fintype κ] (u v : κ → ℂ) : ‖star u ⬝ᵥ v‖ ≤ vn u * vn v := by
  have h := norm_inner_le_norm (𝕜 := ℂ) ((EuclideanSpace.equiv κ ℂ).symm u)
    ((EuclideanSpace.equiv κ ℂ).symm v)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  have e : ((EuclideanSpace.equiv κ ℂ).symm v).ofLp ⬝ᵥ star ((EuclideanSpace.equiv κ ℂ).symm u).ofLp =
      star u ⬝ᵥ v := by
    rw [dotProduct_comm]; rfl
  rw [e] at h
  exact h

/-- trace through the columns of a unitary -/
theorem trace_eq_sum_col (U M : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) :
    M.trace = ∑ i, star (fun k => U k i) ⬝ᵥ (M *ᵥ fun k => U k i) := by
  have h1 : M.trace = (star U * M * U).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hU', Matrix.mul_one]
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.star_apply, dotProduct, Pi.star_apply,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

theorem traceNorm_eq (Y : Matrix ι ι ℂ) :
    traceNorm Y = ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self Y).eigenvalues i) := by
  set hQ := Matrix.isHermitian_conjTranspose_mul_self Y
  unfold traceNorm
  rw [hQ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp

/-- the column data of `Y†Y` -/
theorem col_facts (Y : Matrix ι ι ℂ) (i : ι) :
    let hQ := Matrix.isHermitian_conjTranspose_mul_self Y
    let c : ι → ℂ := fun k => (hQ.eigenvectorUnitary : Matrix ι ι ℂ) k i
    vn c = 1 ∧ vn (Y *ᵥ c) = Real.sqrt (hQ.eigenvalues i) := by
  intro hQ c
  set U := (hQ.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hc1 : star c ⬝ᵥ c = 1 := by
    have := congrFun (congrFun hUU i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    simp only [Matrix.star_apply] at this
    simp only [dotProduct, Pi.star_apply, c]
    exact this
  have hvn1 : vn c = 1 := by
    have h := dot_self c
    rw [hc1] at h
    have h2 : vn c ^ 2 = 1 := by exact_mod_cast h.symm
    have h0 := vn_nonneg c
    nlinarith
  refine ⟨hvn1, ?_⟩
  have hceq : c = ⇑(hQ.eigenvectorBasis i) := by
    funext k; simp [c]
  have heig : (Yᴴ * Y) *ᵥ c = (hQ.eigenvalues i : ℂ) • c := by
    rw [hceq, Matrix.IsHermitian.mulVec_eigenvectorBasis]
    rfl
  have hsq : star (Y *ᵥ c) ⬝ᵥ (Y *ᵥ c) = (hQ.eigenvalues i : ℂ) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, heig,
      dotProduct_smul, hc1]
    simp
  have h := dot_self (Y *ᵥ c)
  rw [hsq] at h
  have h2 : vn (Y *ᵥ c) ^ 2 = hQ.eigenvalues i := by exact_mod_cast h.symm
  rw [← h2, Real.sqrt_sq (vn_nonneg _)]

/-- `Re Tr(WY) ≤ ‖W‖ ‖Y‖₁` -/
theorem re_trace_le (W Y : Matrix ι ι ℂ) : (W * Y).trace.re ≤ ‖W‖ * traceNorm Y := by
  set hQ := Matrix.isHermitian_conjTranspose_mul_self Y
  set U := (hQ.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  rw [trace_eq_sum_col U (W * Y) hUU hUU', traceNorm_eq, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  obtain ⟨h1, h2⟩ := col_facts Y i
  set c : ι → ℂ := fun k => U k i
  rw [← Matrix.mulVec_mulVec]
  calc (star c ⬝ᵥ (W *ᵥ (Y *ᵥ c))).re ≤ ‖star c ⬝ᵥ (W *ᵥ (Y *ᵥ c))‖ := Complex.re_le_norm _
    _ ≤ vn c * vn (W *ᵥ (Y *ᵥ c)) := norm_dot_le _ _
    _ ≤ 1 * (‖W‖ * vn (Y *ᵥ c)) := by
        rw [h1]; exact mul_le_mul_of_nonneg_left (vn_mulVec W _) zero_le_one
    _ = ‖W‖ * Real.sqrt (hQ.eigenvalues i) := by rw [h2, one_mul]

theorem norm_diag_le (v : ι → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) : ‖(Matrix.diagonal v : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg zero_le_one |>.mpr hv

theorem norm_unitary_le (U : Matrix ι ι ℂ) (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [← Matrix.star_eq_conjTranspose, hU] at h
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact norm_diag_le _ (fun i => by simp)
  have h0 := norm_nonneg U
  nlinarith

/-- a contraction attaining the trace norm -/
theorem exists_dual (Y : Matrix ι ι ℂ) :
    ∃ W : Matrix ι ι ℂ, ‖W‖ ≤ 1 ∧ (W * Y).trace.re = traceNorm Y := by
  set hQ := Matrix.isHermitian_conjTranspose_mul_self Y
  set U := (hQ.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set μ := hQ.eigenvalues
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => (Matrix.posSemidef_conjTranspose_mul_self Y).eigenvalues_nonneg i
  have hD : star U * (Yᴴ * Y) * U = Matrix.diagonal (fun i => (μ i : ℂ)) := by
    have := hQ.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  set lam : ι → ℝ := fun i => if μ i = 0 then 0 else 1 / Real.sqrt (μ i) with hlam
  set Λ : Matrix ι ι ℂ := Matrix.diagonal (fun i => (lam i : ℂ)) with hΛ
  refine ⟨U * Λ * star U * Yᴴ, ?_, ?_⟩
  · -- norm bound
    have hWW : (U * Λ * star U * Yᴴ) * (U * Λ * star U * Yᴴ)ᴴ =
        U * Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ)) * star U := by
      have hΛh : Λᴴ = Λ := by
        rw [hΛ, Matrix.diagonal_conjTranspose]
        congr 1; funext i; simp
      have hsU : (star U)ᴴ = U := by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hΛh, hsU, ← Matrix.star_eq_conjTranspose]
      calc U * Λ * star U * Yᴴ * (Y * (U * (Λ * star U)))
          = U * Λ * (star U * (Yᴴ * Y) * U) * Λ * star U := by simp only [Matrix.mul_assoc]
        _ = U * Λ * Matrix.diagonal (fun i => (μ i : ℂ)) * Λ * star U := by rw [hD]
        _ = U * Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ)) * star U := by
            rw [hΛ, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc U,
              Matrix.diagonal_mul_diagonal]
            congr 3
            funext i
            push_cast; ring
    have hv : ∀ i, ‖((lam i * μ i * lam i : ℝ) : ℂ)‖ ≤ 1 := by
      intro i
      rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [hlam]
      split_ifs with h
      · simp
      · have hpos : 0 < μ i := lt_of_le_of_ne (hμ0 i) (Ne.symm h)
        have hs : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ0 i)
        have hs0 : 0 < Real.sqrt (μ i) := Real.sqrt_pos.mpr hpos
        have : 1 / Real.sqrt (μ i) * μ i * (1 / Real.sqrt (μ i)) = 1 := by
          field_simp; linarith
        rw [this]; simp
    have hn : ‖(U * Λ * star U * Yᴴ) * (U * Λ * star U * Yᴴ)ᴴ‖ ≤ 1 := by
      rw [hWW]
      have hsU : star (star U) * star U = 1 := by rw [star_star]; exact hUU'
      calc ‖U * Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ)) * star U‖
          ≤ ‖U * Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ))‖ * ‖star U‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖U‖ * ‖Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ))‖) * ‖star U‖ := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ (1 * 1) * 1 := by
            gcongr
            · exact norm_unitary_le U hUU
            · exact norm_diag_le _ hv
            · exact norm_unitary_le (star U) hsU
        _ = 1 := by ring
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (U * Λ * star U * Yᴴ)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
    rw [h] at hn
    have h0 := norm_nonneg (U * Λ * star U * Yᴴ)
    nlinarith
  · -- trace identity
    have htr : (U * Λ * star U * Yᴴ * Y).trace = (Λ * (star U * (Yᴴ * Y) * U)).trace := by
      rw [show U * Λ * star U * Yᴴ * Y = U * (Λ * star U * Yᴴ * Y) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      congr 1
      simp only [Matrix.mul_assoc]
    rw [htr, hD, hΛ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum,
      traceNorm_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    change lam i * μ i = Real.sqrt (μ i)
    simp only [hlam]
    split_ifs with h
    · rw [h, Real.sqrt_zero, zero_mul]
    · have hpos : 0 < μ i := lt_of_le_of_ne (hμ0 i) (Ne.symm h)
      have hs : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ0 i)
      have hs0 : 0 < Real.sqrt (μ i) := Real.sqrt_pos.mpr hpos
      field_simp
      linarith

theorem traceNorm_nonneg (Y : Matrix ι ι ℂ) : 0 ≤ traceNorm Y := by
  rw [traceNorm_eq]
  exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)

theorem traceNorm_le_of (Y : Matrix ι ι ℂ) (c : ℝ)
    (h : ∀ W : Matrix ι ι ℂ, ‖W‖ ≤ 1 → (W * Y).trace.re ≤ c) : traceNorm Y ≤ c := by
  obtain ⟨W, hW, hWY⟩ := exists_dual Y
  rw [← hWY]; exact h W hW

theorem traceNorm_eq_zero {Y : Matrix ι ι ℂ} (h : traceNorm Y = 0) : Y = 0 := by
  set hQ := Matrix.isHermitian_conjTranspose_mul_self Y
  have hμ0 : ∀ i, 0 ≤ hQ.eigenvalues i := fun i =>
    (Matrix.posSemidef_conjTranspose_mul_self Y).eigenvalues_nonneg i
  rw [traceNorm_eq] at h
  have hall : ∀ i, Real.sqrt (hQ.eigenvalues i) = 0 := by
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.sqrt_nonneg (hQ.eigenvalues j))).mp h
    exact this i (Finset.mem_univ i)
  have hz : ∀ i, hQ.eigenvalues i = 0 := by
    intro i
    have := hall i
    rwa [Real.sqrt_eq_zero (hμ0 i)] at this
  have hQ0 : Yᴴ * Y = 0 := by
    rw [hQ.spectral_theorem]
    have : (RCLike.ofReal ∘ hQ.eigenvalues : ι → ℂ) = 0 := by
      funext i; simp [hz i]
    rw [this]
    simp
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hQ0

theorem opNorm_le_of_vn {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (M : Matrix κ μ ℂ)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ y, vn (M *ᵥ y) ≤ c * vn y) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc (fun x => h (WithLp.ofLp x))

theorem vn_sq {κ : Type*} [Fintype κ] (v : κ → ℂ) : vn v ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
  unfold vn
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem star_dot_conjTranspose_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ] (A : Matrix κ μ ℂ)
    (x : μ → ℂ) (v : κ → ℂ) : star x ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ x) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]

/-- generalized Kraus duality bound -/
theorem norm_sum_conj_le {κ μ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    [Fintype ν]
    (A B : ν → Matrix κ μ ℂ) (W : Matrix κ κ ℂ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : ∀ x, ∑ a, vn (A a *ᵥ x) ^ 2 ≤ α ^ 2 * vn x ^ 2)
    (hB : ∀ y, ∑ a, vn (B a *ᵥ y) ^ 2 ≤ β ^ 2 * vn y ^ 2) :
    ‖∑ a, (A a)ᴴ * W * B a‖ ≤ ‖W‖ * α * β := by
  apply opNorm_le_of_vn _ _ (by positivity)
  intro y
  set M := ∑ a, (A a)ᴴ * W * B a
  set z := M *ᵥ y
  have hz_expand : z = ∑ a, (A a)ᴴ *ᵥ (W *ᵥ (B a *ᵥ y)) := by
    simp only [z, M, Matrix.sum_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hz : star z ⬝ᵥ z = ∑ a, star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y)) := by
    calc star z ⬝ᵥ z = star z ⬝ᵥ (∑ a, (A a)ᴴ *ᵥ (W *ᵥ (B a *ᵥ y))) := by rw [← hz_expand]
      _ = ∑ a, star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y)) := by
        rw [dotProduct_sum]
        exact Finset.sum_congr rfl (fun a _ => star_dot_conjTranspose_mulVec _ _ _)
  have h1 : vn z ^ 2 ≤ ‖W‖ * (Real.sqrt (∑ a, vn (A a *ᵥ z) ^ 2) * Real.sqrt (∑ a, vn (B a *ᵥ y) ^ 2)) := by
    have e := dot_self z
    rw [hz] at e
    have e2 : vn z ^ 2 = (∑ a, star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y))).re := by
      rw [e, Complex.ofReal_re]
    rw [e2, Complex.re_sum]
    calc ∑ a, (star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y))).re
        ≤ ∑ a, ‖W‖ * (vn (A a *ᵥ z) * vn (B a *ᵥ y)) := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          calc (star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y))).re
              ≤ ‖star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y))‖ := Complex.re_le_norm _
            _ ≤ vn (A a *ᵥ z) * vn (W *ᵥ (B a *ᵥ y)) := norm_dot_le _ _
            _ ≤ vn (A a *ᵥ z) * (‖W‖ * vn (B a *ᵥ y)) :=
                mul_le_mul_of_nonneg_left (vn_mulVec _ _) (vn_nonneg _)
            _ = ‖W‖ * (vn (A a *ᵥ z) * vn (B a *ᵥ y)) := by ring
      _ = ‖W‖ * ∑ a, vn (A a *ᵥ z) * vn (B a *ᵥ y) := by rw [Finset.mul_sum]
      _ ≤ ‖W‖ * (Real.sqrt (∑ a, vn (A a *ᵥ z) ^ 2) * Real.sqrt (∑ a, vn (B a *ᵥ y) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (norm_nonneg _)
  have h2 : Real.sqrt (∑ a, vn (A a *ᵥ z) ^ 2) ≤ α * vn z := by
    rw [Real.sqrt_le_left (mul_nonneg hα (vn_nonneg z))]
    calc ∑ a, vn (A a *ᵥ z) ^ 2 ≤ α ^ 2 * vn z ^ 2 := hA z
      _ = (α * vn z) ^ 2 := by ring
  have h3 : Real.sqrt (∑ a, vn (B a *ᵥ y) ^ 2) ≤ β * vn y := by
    rw [Real.sqrt_le_left (mul_nonneg hβ (vn_nonneg y))]
    calc ∑ a, vn (B a *ᵥ y) ^ 2 ≤ β ^ 2 * vn y ^ 2 := hB y
      _ = (β * vn y) ^ 2 := by ring
  have h4 : vn z ^ 2 ≤ ‖W‖ * ((α * vn z) * (β * vn y)) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by have := vn_nonneg z; positivity)
  have hz0 := vn_nonneg z
  have hy0 := vn_nonneg y
  have hW0 := norm_nonneg W
  rcases eq_or_lt_of_le hz0 with h | h
  · rw [← h]; positivity
  · have : vn z ≤ ‖W‖ * α * β * vn y := by
      have h5 : vn z * vn z ≤ vn z * (‖W‖ * α * β * vn y) := by nlinarith
      exact le_of_mul_le_mul_left h5 h
    exact this

theorem trace_sandwich {κ μ : Type*} [Fintype κ] [Fintype μ] (W : Matrix κ κ ℂ) (C : Matrix κ μ ℂ)
    (Z : Matrix μ μ ℂ) (D : Matrix κ μ ℂ) :
    (W * (C * Z * Dᴴ)).trace = (Dᴴ * W * C * Z).trace := by
  rw [show W * (C * Z * Dᴴ) = (W * C * Z) * Dᴴ by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- contraction of the trace norm under a Kraus-type sum -/
theorem traceNorm_kraus_le {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν]
    (A : ν → Matrix κ ι ℂ) (hA : ∀ x, ∑ a, vn (A a *ᵥ x) ^ 2 ≤ 1 ^ 2 * vn x ^ 2) (Z : Matrix ι ι ℂ) :
    traceNorm (∑ a, A a * Z * (A a)ᴴ) ≤ traceNorm Z := by
  apply traceNorm_le_of
  intro W hW
  have e : (W * ∑ a, A a * Z * (A a)ᴴ).trace = ((∑ a, (A a)ᴴ * W * A a) * Z).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [trace_sandwich]
  rw [e]
  calc ((∑ a, (A a)ᴴ * W * A a) * Z).trace.re ≤ ‖∑ a, (A a)ᴴ * W * A a‖ * traceNorm Z :=
        re_trace_le _ _
    _ ≤ (‖W‖ * 1 * 1) * traceNorm Z := by
        gcongr
        · exact traceNorm_nonneg Z
        · exact norm_sum_conj_le A A W 1 1 zero_le_one zero_le_one hA hA
    _ ≤ traceNorm Z := by
        have := traceNorm_nonneg Z
        nlinarith

/-- difference of two Kraus-type sums -/
theorem traceNorm_kraus_sub_le {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν]
    (C D : ν → Matrix κ ι ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hC : ∀ x, ∑ a, vn (C a *ᵥ x) ^ 2 ≤ 1 ^ 2 * vn x ^ 2)
    (hD : ∀ x, ∑ a, vn (D a *ᵥ x) ^ 2 ≤ 1 ^ 2 * vn x ^ 2)
    (hΔ : ∀ x, ∑ a, vn ((C a - D a) *ᵥ x) ^ 2 ≤ ε ^ 2 * vn x ^ 2) (Z : Matrix ι ι ℂ) :
    traceNorm (∑ a, C a * Z * (C a)ᴴ - ∑ a, D a * Z * (D a)ᴴ) ≤ 2 * ε * traceNorm Z := by
  apply traceNorm_le_of
  intro W hW
  have e : (W * (∑ a, C a * Z * (C a)ᴴ - ∑ a, D a * Z * (D a)ᴴ)).trace =
      ((∑ a, (C a)ᴴ * W * (C a - D a)) * Z).trace + ((∑ a, (C a - D a)ᴴ * W * D a) * Z).trace := by
    rw [← Finset.sum_sub_distrib, Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum,
      Matrix.sum_mul, Matrix.trace_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have : C a * Z * (C a)ᴴ - D a * Z * (D a)ᴴ = (C a - D a) * Z * (C a)ᴴ + D a * Z * (C a - D a)ᴴ := by
      rw [Matrix.conjTranspose_sub]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [this, Matrix.mul_add, Matrix.trace_add, trace_sandwich, trace_sandwich]
  rw [e, Complex.add_re]
  have h1 := re_trace_le (∑ a, (C a)ᴴ * W * (C a - D a)) Z
  have h2 := re_trace_le (∑ a, (C a - D a)ᴴ * W * D a) Z
  have n1 : ‖∑ a, (C a)ᴴ * W * (C a - D a)‖ ≤ ‖W‖ * 1 * ε :=
    norm_sum_conj_le C (fun a => C a - D a) W 1 ε zero_le_one hε hC hΔ
  have n2 : ‖∑ a, (C a - D a)ᴴ * W * D a‖ ≤ ‖W‖ * ε * 1 :=
    norm_sum_conj_le (fun a => C a - D a) D W ε 1 hε zero_le_one hΔ hD
  have ht := traceNorm_nonneg Z
  have hW0 := norm_nonneg W
  have m1 : ‖∑ a, (C a)ᴴ * W * (C a - D a)‖ * traceNorm Z ≤ ε * traceNorm Z := by
    apply mul_le_mul_of_nonneg_right _ ht
    nlinarith
  have m2 : ‖∑ a, (C a - D a)ᴴ * W * D a‖ * traceNorm Z ≤ ε * traceNorm Z := by
    apply mul_le_mul_of_nonneg_right _ ht
    nlinarith
  linarith

theorem traceNorm_add_le (X Y : Matrix ι ι ℂ) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  apply traceNorm_le_of
  intro W hW
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := re_trace_le W X
  have h2 := re_trace_le W Y
  have := traceNorm_nonneg X
  have := traceNorm_nonneg Y
  have hW0 := norm_nonneg W
  nlinarith

theorem trace_psd_mul_nonneg (Y P : Matrix ι ι ℂ) (hY : Y.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ (Y * P).trace.re := by
  set hPh := hP.1
  set U := (hPh.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  rw [trace_eq_sum_col U (Y * P) hUU hUU', Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have hc : (fun k => U k i) = ⇑(hPh.eigenvectorBasis i) := by funext k; simp [U]
  rw [← Matrix.mulVec_mulVec, hc, hPh.mulVec_eigenvectorBasis, Matrix.mulVec_smul, dotProduct_smul]
  rw [← hc]
  have h1 := hY.dotProduct_mulVec_nonneg (fun k => U k i)
  have h2 := hP.eigenvalues_nonneg i
  rw [Complex.real_smul, Complex.re_ofReal_mul]
  exact mul_nonneg h2 (Complex.nonneg_iff.mp h1).1


/-- matrix square root -/
noncomputable def rt (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := cfc Real.sqrt A

theorem rt_herm (A : Matrix ι ι ℂ) : (rt A)ᴴ = rt A := by
  have : IsSelfAdjoint (cfc Real.sqrt A) := cfc_predicate _ _
  exact this

theorem rt_mul_self (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : rt A * rt A = A := by
  unfold rt
  have hsa : IsSelfAdjoint A := hA.isHermitian
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  conv_rhs => rw [← cfc_id' ℝ A]
  apply cfc_congr
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  simp [Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]


theorem trace_mul_self_re (X : Matrix ι ι ℂ) :
    (X * Xᴴ).trace.re = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem trace_ct_mul_self_re (Y : Matrix ι ι ℂ) :
    (Yᴴ * Y).trace.re = ∑ i, ∑ j, ‖Y j i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Hilbert–Schmidt Cauchy–Schwarz -/
theorem hs_cs (X Y : Matrix ι ι ℂ) :
    ‖(X * Y).trace‖ ≤ Real.sqrt (X * Xᴴ).trace.re * Real.sqrt (Yᴴ * Y).trace.re := by
  rw [trace_mul_self_re, trace_ct_mul_self_re]
  have h1 : ‖(X * Y).trace‖ ≤ ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι),
      ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [norm_mul]
  refine h1.trans ?_
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι))
    (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.2 p.1‖)
  refine h2.trans (le_of_eq ?_)
  rw [Finset.sum_product, Finset.sum_product]

theorem one_sub_ct_mul_psd (W : Matrix ι ι ℂ) (hW : ‖W‖ ≤ 1) : (1 - Wᴴ * W).PosSemidef := by
  have hh : (1 - Wᴴ * W)ᴴ = 1 - Wᴴ * W := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh (fun v => ?_)
  have e : star v ⬝ᵥ ((1 - Wᴴ * W) *ᵥ v) = (((vn v ^ 2 - vn (W *ᵥ v) ^ 2 : ℝ)) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      star_dot_conjTranspose_mulVec, dot_self, dot_self]
    push_cast; ring
  rw [e]
  have h1 := vn_mulVec W v
  have h0 := vn_nonneg (W *ᵥ v)
  have h0' := vn_nonneg v
  have : vn (W *ᵥ v) ≤ vn v := h1.trans (by nlinarith)
  have : (0 : ℝ) ≤ vn v ^ 2 - vn (W *ᵥ v) ^ 2 := by nlinarith
  exact_mod_cast this

theorem trace_contract (W ω : Matrix ι ι ℂ) (hW : ‖W‖ ≤ 1) (hω : ω.PosSemidef) :
    (ω * (Wᴴ * W)).trace.re ≤ ω.trace.re := by
  have h := trace_psd_mul_nonneg ω (1 - Wᴴ * W) hω (one_sub_ct_mul_psd W hW)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at h
  linarith

/-- trace norm of a Jordan product -/
theorem traceNorm_jop_le (ω B : Matrix ι ι ℂ) (hω : ω.PosSemidef) (hB : Bᴴ = B) :
    traceNorm ((1 / 2 : ℂ) • (ω * B + B * ω)) ≤
      Real.sqrt ω.trace.re * Real.sqrt (ω * B * B).trace.re := by
  obtain ⟨W, hW, hWY⟩ := exists_dual ((1 / 2 : ℂ) • (ω * B + B * ω))
  rw [← hWY]
  set R := rt ω
  have hR : Rᴴ = R := rt_herm ω
  have hRR : R * R = ω := rt_mul_self ω hω
  have hWn : ‖Wᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hW
  have hω' : ω = R * R := hRR.symm
  -- first term
  have t1 : ‖(W * (ω * B)).trace‖ ≤ Real.sqrt ω.trace.re * Real.sqrt (ω * B * B).trace.re := by
    have e : (W * (ω * B)).trace = ((W * R) * (R * B)).trace := by
      rw [hω']; simp only [Matrix.mul_assoc]
    rw [e]
    refine (hs_cs _ _).trans ?_
    have a1 : ((W * R) * (W * R)ᴴ).trace.re ≤ ω.trace.re := by
      rw [Matrix.conjTranspose_mul, hR]
      have : ((W * R) * (R * Wᴴ)).trace = (ω * (Wᴴ * W)).trace := by
        rw [hω']
        rw [show W * R * (R * Wᴴ) = W * (R * R * Wᴴ) by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        try simp only [Matrix.mul_assoc]
      rw [this]
      exact trace_contract W ω hW hω
    have a2 : ((R * B)ᴴ * (R * B)).trace.re = (ω * B * B).trace.re := by
      rw [Matrix.conjTranspose_mul, hR, hB]
      have : (B * R * (R * B)).trace = (ω * B * B).trace := by
        rw [hω', show B * R * (R * B) = B * (R * R * B) by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        try simp only [Matrix.mul_assoc]
      rw [this]
    rw [a2]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt a1) (Real.sqrt_nonneg _)
  -- second term
  have t2 : ‖(W * (B * ω)).trace‖ ≤ Real.sqrt ω.trace.re * Real.sqrt (ω * B * B).trace.re := by
    have e : (W * (B * ω)).trace = ((R * W) * (B * R)).trace := by
      rw [hω', show W * (B * (R * R)) = (W * B * R) * R by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e]
    refine (hs_cs _ _).trans ?_
    have a1 : ((R * W) * (R * W)ᴴ).trace.re ≤ ω.trace.re := by
      rw [Matrix.conjTranspose_mul, hR]
      have : ((R * W) * (Wᴴ * R)).trace = (ω * (Wᴴᴴ * Wᴴ)).trace := by
        rw [Matrix.conjTranspose_conjTranspose, hω']
        rw [show R * W * (Wᴴ * R) = (R * W * Wᴴ) * R by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        try simp only [Matrix.mul_assoc]
      rw [this]
      exact trace_contract Wᴴ ω hWn hω
    have a2 : ((B * R)ᴴ * (B * R)).trace.re = (ω * B * B).trace.re := by
      rw [Matrix.conjTranspose_mul, hR, hB]
      have : (R * B * (B * R)).trace = (ω * B * B).trace := by
        rw [hω', show R * B * (B * R) = (R * B * B) * R by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        try simp only [Matrix.mul_assoc]
      rw [this]
    rw [a2]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt a1) (Real.sqrt_nonneg _)
  have e : (W * ((1 / 2 : ℂ) • (ω * B + B * ω))).trace =
      (1 / 2 : ℂ) * ((W * (ω * B)).trace + (W * (B * ω)).trace) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, smul_eq_mul]
  rw [e]
  have hre : ((1 / 2 : ℂ) * ((W * (ω * B)).trace + (W * (B * ω)).trace)).re ≤
      (1 / 2) * (‖(W * (ω * B)).trace‖ + ‖(W * (B * ω)).trace‖) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, Complex.add_re]
    have := Complex.re_le_norm ((W * (ω * B)).trace)
    have := Complex.re_le_norm ((W * (B * ω)).trace)
    linarith
  linarith

end TN

namespace L3

open TN
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem conj_mul_diag (U : Matrix d d ℂ) (hUU : star U * U = 1) (v w : d → ℂ) :
    (U * Matrix.diagonal v * star U) * (U * Matrix.diagonal w * star U) =
      U * Matrix.diagonal (fun i => v i * w i) * star U := by
  rw [show U * Matrix.diagonal v * star U * (U * Matrix.diagonal w * star U) =
      U * Matrix.diagonal v * (star U * U) * Matrix.diagonal w * star U by simp only [Matrix.mul_assoc],
    hUU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

theorem spec (σ : Matrix d d ℂ) (hσ : σ.IsHermitian) : σ = (hσ.eigenvectorUnitary : Matrix d d ℂ) *
    Matrix.diagonal (fun i => ((hσ.eigenvalues i : ℝ) : ℂ)) * star (hσ.eigenvectorUnitary : Matrix d d ℂ) := by
  conv_lhs => rw [hσ.spectral_theorem]
  rfl

theorem kerProj_spec (σ : Matrix d d ℂ) (hσ : σ.IsHermitian) : kerProj σ =
    (hσ.eigenvectorUnitary : Matrix d d ℂ) *
      Matrix.diagonal (fun i => (((if hσ.eigenvalues i = 0 then 1 else 0 : ℝ)) : ℂ)) *
      star (hσ.eigenvectorUnitary : Matrix d d ℂ) := by
  unfold kerProj
  rw [hσ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

section K

variable (σ : Matrix d d ℂ) (hσ : σ.IsHermitian)
include hσ

theorem K_sq : kerProj σ * kerProj σ = kerProj σ := by
  rw [kerProj_spec σ hσ, conj_mul_diag _ (Unitary.coe_star_mul_self _)]
  congr 3
  funext i
  split_ifs <;> simp

theorem K_herm : (kerProj σ)ᴴ = kerProj σ := by
  rw [kerProj_spec σ hσ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
    ← Matrix.star_eq_conjTranspose, star_star, ← Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  congr 3
  funext i
  simp [Complex.conj_ofReal]

theorem K_sigma : kerProj σ * σ = 0 := by
  conv_lhs => rw [kerProj_spec σ hσ]
  conv_lhs => arg 2; rw [spec σ hσ]
  rw [conj_mul_diag _ (Unitary.coe_star_mul_self _)]
  have : (fun i => (((if hσ.eigenvalues i = 0 then 1 else 0 : ℝ)) : ℂ) * ((hσ.eigenvalues i : ℝ) : ℂ)) =
      fun _ => 0 := by
    funext i; split_ifs with h <;> simp [h]
  rw [this, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

theorem sigma_K : σ * kerProj σ = 0 := by
  have h := congrArg Matrix.conjTranspose (K_sigma σ hσ)
  rw [Matrix.conjTranspose_mul, K_herm σ hσ, hσ.eq, Matrix.conjTranspose_zero] at h
  exact h

theorem K_psd : (kerProj σ).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (kerProj σ)
  rwa [K_herm σ hσ, K_sq σ hσ] at h

theorem one_sub_K_psd : (1 - kerProj σ).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - kerProj σ)
  have e : (1 - kerProj σ)ᴴ * (1 - kerProj σ) = 1 - kerProj σ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, K_herm σ hσ, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, K_sq σ hσ]
    abel
  rwa [e] at h

theorem trace_K_jop (Z : Matrix d d ℂ) : (kerProj σ * Jop σ Z).trace = 0 := by
  unfold Jop
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc,
    K_sigma σ hσ, Matrix.zero_mul, Matrix.trace_zero, zero_add,
    show kerProj σ * (Z * σ) = (kerProj σ * Z) * σ by rw [Matrix.mul_assoc], Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, sigma_K σ hσ, Matrix.zero_mul, Matrix.trace_zero, smul_zero]

end K

theorem range_jop (σ : Matrix d d ℂ) (hσ : σ.PosSemidef) (R : Matrix d d ℂ) (hR : Rᴴ = R)
    (hKRK : kerProj σ * R * kerProj σ = 0) : ∃ Z : Matrix d d ℂ, Z.IsHermitian ∧ Jop σ Z = R := by
  set hh := hσ.1
  set U := (hh.eigenvectorUnitary : Matrix d d ℂ) with hUdef
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set s := hh.eigenvalues with hsdef
  have hs0 : ∀ i, 0 ≤ s i := fun i => hσ.eigenvalues_nonneg i
  set Rt := star U * R * U with hRt
  have hRt_herm : Rtᴴ = Rt := by
    rw [hRt, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hzero : ∀ i j, s i = 0 → s j = 0 → Rt i j = 0 := by
    intro i j hi hj
    have hK := kerProj_spec σ hh
    set D1 := Matrix.diagonal (fun i => (((if s i = 0 then 1 else 0 : ℝ)) : ℂ)) with hD1
    have hKU : kerProj σ * U = U * D1 := by
      rw [hK, Matrix.mul_assoc, hUU, Matrix.mul_one]
    have hUK : star U * kerProj σ = D1 * star U := by
      rw [hK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    have e : star U * (kerProj σ * R * kerProj σ) * U = D1 * Rt * D1 := by
      rw [hRt, show star U * (kerProj σ * R * kerProj σ) * U = (star U * kerProj σ) * R * (kerProj σ * U) by
        simp only [Matrix.mul_assoc], hUK, hKU]
      simp only [Matrix.mul_assoc]
    rw [hKRK, Matrix.mul_zero, Matrix.zero_mul] at e
    have := congrFun (congrFun e i) j
    rw [hD1, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    simp only [Matrix.zero_apply, hi, hj, if_true, Complex.ofReal_one, one_mul, mul_one] at this
    exact this.symm
  set Zt : Matrix d d ℂ := Matrix.of fun i j =>
    if s i + s j = 0 then 0 else ((2 / (s i + s j) : ℝ) : ℂ) * Rt i j with hZt
  refine ⟨U * Zt * star U, ?_, ?_⟩
  · -- Hermitian
    have hZth : Ztᴴ = Zt := by
      ext i j
      simp only [hZt, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [add_comm (s j) (s i)]
      split_ifs
      · simp
      · have := congrFun (congrFun hRt_herm i) j
        rw [Matrix.conjTranspose_apply] at this
        rw [star_mul', this, Complex.star_def, Complex.conj_ofReal]
    show (U * Zt * star U)ᴴ = U * Zt * star U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZth, ← Matrix.star_eq_conjTranspose,
      star_star, ← Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  · -- Jop
    have hspec := spec σ hh
    have hJ : (1 / 2 : ℂ) • (Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)) * Zt +
        Zt * Matrix.diagonal (fun i => ((s i : ℝ) : ℂ))) = Rt := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hZt,
        Matrix.of_apply, smul_eq_mul]
      split_ifs with h
      · have hi : s i = 0 := by linarith [hs0 i, hs0 j]
        have hj : s j = 0 := by linarith [hs0 i, hs0 j]
        rw [hzero i j hi hj]; simp
      · have hpos : (s i + s j) ≠ 0 := h
        have : ((s i : ℝ) : ℂ) * (((2 / (s i + s j) : ℝ) : ℂ) * Rt i j) +
            ((2 / (s i + s j) : ℝ) : ℂ) * Rt i j * ((s j : ℝ) : ℂ) =
            (((s i + s j) * (2 / (s i + s j)) : ℝ) : ℂ) * Rt i j := by
          push_cast; ring
        rw [this, show (s i + s j) * (2 / (s i + s j)) = 2 by field_simp]
        push_cast; ring
    unfold Jop
    conv_lhs => rw [hspec]
    rw [show U * Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)) * star U * (U * Zt * star U) =
        U * (Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)) * (star U * U) * Zt) * star U by
          simp only [Matrix.mul_assoc],
      show U * Zt * star U * (U * Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)) * star U) =
        U * (Zt * (star U * U) * Matrix.diagonal (fun i => ((s i : ℝ) : ℂ))) * star U by
          simp only [Matrix.mul_assoc],
      hUU, Matrix.mul_one, Matrix.mul_one, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul,
      ← Matrix.mul_smul, hJ, hRt]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', Matrix.one_mul, Matrix.mul_assoc, hUU', Matrix.mul_one]

theorem tn_psd_le (X : Matrix d d ℂ) (hX : X.PosSemidef) : traceNorm X ≤ X.trace.re := by
  obtain ⟨W, hW, hWX⟩ := exists_dual X
  rw [← hWX]
  set S := rt X
  have hS : Sᴴ = S := rt_herm X
  have hSS : S * S = X := rt_mul_self X hX
  have e : (W * X).trace = ((W * S) * S).trace := by rw [← hSS, Matrix.mul_assoc]
  have h1 := hs_cs (W * S) S
  have a1 : ((W * S) * (W * S)ᴴ).trace.re ≤ X.trace.re := by
    rw [Matrix.conjTranspose_mul, hS]
    have : ((W * S) * (S * Wᴴ)).trace = (X * (Wᴴ * W)).trace := by
      rw [← hSS, show W * S * (S * Wᴴ) = W * (S * S * Wᴴ) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [this]
    exact trace_contract W X hW hX
  have a2 : (Sᴴ * S).trace.re = X.trace.re := by rw [hS, hSS]
  have hX0 : 0 ≤ X.trace.re := by
    have := trace_psd_mul_nonneg X 1 hX Matrix.PosSemidef.one
    rwa [Matrix.mul_one] at this
  calc (W * X).trace.re ≤ ‖(W * X).trace‖ := Complex.re_le_norm _
    _ = ‖((W * S) * S).trace‖ := by rw [e]
    _ ≤ Real.sqrt ((W * S) * (W * S)ᴴ).trace.re * Real.sqrt (Sᴴ * S).trace.re := h1
    _ ≤ Real.sqrt X.trace.re * Real.sqrt X.trace.re := by
        rw [a2]; exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt a1) (Real.sqrt_nonneg _)
    _ = X.trace.re := Real.mul_self_sqrt hX0

theorem plusNorm_ge (X : Matrix d d ℂ) : X.trace.re ≤ plusNorm X := by
  unfold plusNorm
  have h1 := Complex.re_le_norm X.trace
  have h2 := re_trace_le (1 : Matrix d d ℂ) X
  rw [Matrix.one_mul] at h2
  have h3 : ‖(1 : Matrix d d ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact norm_diag_le _ (fun i => by simp)
  have h4 := traceNorm_nonneg X
  have h5 : ‖(1 : Matrix d d ℂ)‖ * traceNorm X ≤ traceNorm X := by
    have := norm_nonneg (1 : Matrix d d ℂ)
    nlinarith
  linarith

theorem plusNorm_psd_le (X : Matrix d d ℂ) (hX : X.PosSemidef) : plusNorm X ≤ X.trace.re := by
  unfold plusNorm
  have h1 : ‖X.trace‖ = X.trace.re := by
    have h0 := hX.trace_nonneg
    have him : X.trace.im = 0 := (Complex.nonneg_iff.mp h0).2.symm
    have hre : 0 ≤ X.trace.re := (Complex.nonneg_iff.mp h0).1
    rw [Complex.norm_eq_sqrt_sq_add_sq, him]
    simp [Real.sqrt_sq hre]
  rw [h1]
  have := tn_psd_le X hX
  linarith

theorem coord_le_cPlusNorm {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ cPlusNorm v := by
  unfold cPlusNorm
  have hsplit : ∑ x, |v x| = |v i| + ∑ x ∈ Finset.univ.erase i, |v x| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsplit2 : ∑ x, v x = v i + ∑ x ∈ Finset.univ.erase i, v x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h3 : |∑ x ∈ Finset.univ.erase i, v x| ≤ ∑ x ∈ Finset.univ.erase i, |v x| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [hsplit, hsplit2]
  have h4 : |v i| ≤ |v i + ∑ x ∈ Finset.univ.erase i, v x| + |∑ x ∈ Finset.univ.erase i, v x| := by
    have := abs_sub_le (v i + ∑ x ∈ Finset.univ.erase i, v x) 0 (∑ x ∈ Finset.univ.erase i, v x)
    have e : v i = (v i + ∑ x ∈ Finset.univ.erase i, v x) - ∑ x ∈ Finset.univ.erase i, v x := by ring
    calc |v i| = |(v i + ∑ x ∈ Finset.univ.erase i, v x) - ∑ x ∈ Finset.univ.erase i, v x| := by rw [← e]
      _ ≤ |v i + ∑ x ∈ Finset.univ.erase i, v x| + |∑ x ∈ Finset.univ.erase i, v x| := abs_sub _ _
  linarith

theorem trace_jop_mul_re (σ Zm : Matrix d d ℂ) : (Jop σ Zm * Zm).trace.re = (σ * Zm * Zm).trace.re := by
  unfold Jop
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add, smul_eq_mul]
  have : (Zm * σ * Zm).trace = (σ * Zm * Zm).trace := by
    rw [Matrix.trace_mul_comm (Zm * σ) Zm, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Zm * Zm) σ,
      Matrix.mul_assoc]
  rw [this, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [← two_mul]
  have h2 : (2 * (σ * Zm * Zm).trace).re = 2 * (σ * Zm * Zm).trace.re := by simp [Complex.mul_re]
  rw [h2]
  ring

/-- `|Tr(A · J_σ(Z))| ≤ √Tr(A A† σ)... ` in the form needed: both halves by Cauchy–Schwarz -/
theorem cs_half1 (A σ Z : Matrix d d ℂ) (hσ : σ.PosSemidef) (hA : Aᴴ = A) (hZ : Zᴴ = Z) :
    ‖(A * (σ * Z)).trace‖ ≤ Real.sqrt (A * A * σ).trace.re * Real.sqrt (σ * Z * Z).trace.re := by
  set S := rt σ
  have hS : Sᴴ = S := rt_herm σ
  have hSS : S * S = σ := rt_mul_self σ hσ
  have e : (A * (σ * Z)).trace = ((A * S) * (S * Z)).trace := by rw [← hSS]; simp only [Matrix.mul_assoc]
  rw [e]
  refine (hs_cs _ _).trans (le_of_eq ?_)
  congr 2
  · rw [Matrix.conjTranspose_mul, hS, hA,
      show A * S * (S * A) = A * (S * S * A) by simp only [Matrix.mul_assoc], hSS,
      Matrix.trace_mul_comm A (σ * A), Matrix.mul_assoc, Matrix.trace_mul_comm σ (A * A)]
  · rw [Matrix.conjTranspose_mul, hS, hZ]
    rw [show Z * S * (S * Z) = Z * (S * S * Z) by simp only [Matrix.mul_assoc], hSS, Matrix.trace_mul_comm]

theorem cs_half2 (A σ Z : Matrix d d ℂ) (hσ : σ.PosSemidef) (hA : Aᴴ = A) (hZ : Zᴴ = Z) :
    ‖(A * (Z * σ)).trace‖ ≤ Real.sqrt (A * A * σ).trace.re * Real.sqrt (σ * Z * Z).trace.re := by
  set S := rt σ
  have hS : Sᴴ = S := rt_herm σ
  have hSS : S * S = σ := rt_mul_self σ hσ
  have e : (A * (Z * σ)).trace = ((S * A) * (Z * S)).trace := by
    rw [← hSS, show A * (Z * (S * S)) = (A * Z * S) * S by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e]
  refine (hs_cs _ _).trans (le_of_eq ?_)
  congr 2
  · rw [Matrix.conjTranspose_mul, hS, hA,
      show S * A * (A * S) = (S * (A * A)) * S by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm (S * (A * A)) S, ← Matrix.mul_assoc S S, hSS, Matrix.trace_mul_comm σ (A * A)]
  · rw [Matrix.conjTranspose_mul, hS, hZ]
    rw [show S * Z * (Z * S) = (S * Z * Z) * S by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, ← hSS]
    simp only [Matrix.mul_assoc]

theorem re_trace_jop_le (A σ Z : Matrix d d ℂ) (hσ : σ.PosSemidef) (hA : Aᴴ = A) (hZ : Zᴴ = Z) :
    |(A * Jop σ Z).trace.re| ≤ Real.sqrt (A * A * σ).trace.re * Real.sqrt (σ * Z * Z).trace.re := by
  unfold Jop
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, smul_eq_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, Complex.add_re]
  have h1 := cs_half1 A σ Z hσ hA hZ
  have h2 := cs_half2 A σ Z hσ hA hZ
  have h3 := Complex.abs_re_le_norm ((A * (σ * Z)).trace)
  have h4 := Complex.abs_re_le_norm ((A * (Z * σ)).trace)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  have := abs_add_le ((A * (σ * Z)).trace.re) ((A * (Z * σ)).trace.re)
  nlinarith

theorem cs_meas (M σ Z : Matrix d d ℂ) (hM : M.PosSemidef) (hσ : σ.PosSemidef) (hZ : Zᴴ = Z) :
    |(M * Jop σ Z).trace.re| ≤ Real.sqrt (M * σ).trace.re * Real.sqrt (M * (Z * σ * Z)).trace.re := by
  set S := rt σ
  have hS : Sᴴ = S := rt_herm σ
  have hSS : S * S = σ := rt_mul_self σ hσ
  set T := rt M
  have hT : Tᴴ = T := rt_herm M
  have hTT : T * T = M := rt_mul_self M hM
  have c1 : ‖(M * (σ * Z)).trace‖ ≤ Real.sqrt (M * σ).trace.re * Real.sqrt (M * (Z * σ * Z)).trace.re := by
    have e : (M * (σ * Z)).trace = ((T * S) * (S * Z * T)).trace := by
      rw [← hTT, ← hSS, show T * T * (S * S * Z) = T * (T * S * S * Z) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e]
    refine (hs_cs _ _).trans (le_of_eq ?_)
    congr 2
    · rw [Matrix.conjTranspose_mul, hS, hT, show T * S * (S * T) = T * (S * S * T) by simp only [Matrix.mul_assoc],
        hSS, Matrix.trace_mul_comm, Matrix.mul_assoc, hTT, Matrix.trace_mul_comm σ M]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS, hT, hZ,
        show T * (Z * S) * (S * Z * T) = T * (Z * (S * S) * Z * T) by simp only [Matrix.mul_assoc], hSS,
        Matrix.trace_mul_comm, show Z * σ * Z * T * T = (Z * σ * Z) * (T * T) by simp only [Matrix.mul_assoc],
        hTT, Matrix.trace_mul_comm]
  have c2 : ‖(M * (Z * σ)).trace‖ ≤ Real.sqrt (M * σ).trace.re * Real.sqrt (M * (Z * σ * Z)).trace.re := by
    have e : (M * (Z * σ)).trace = ((S * T) * (T * Z * S)).trace := by
      rw [← hTT, ← hSS, show T * T * (Z * (S * S)) = (T * T * Z * S) * S by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e]
    refine (hs_cs _ _).trans (le_of_eq ?_)
    congr 2
    · rw [Matrix.conjTranspose_mul, hS, hT, show S * T * (T * S) = S * (T * T * S) by simp only [Matrix.mul_assoc],
        hTT, Matrix.trace_mul_comm, Matrix.mul_assoc, hSS]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS, hT, hZ]
      have e2 : S * (Z * T) * (T * Z * S) = S * (Z * M * Z * S) := by
        rw [← hTT]; simp only [Matrix.mul_assoc]
      rw [e2, Matrix.trace_mul_comm S, show Z * M * Z * S * S = (Z * M * Z) * (S * S) by
          simp only [Matrix.mul_assoc], hSS, Matrix.trace_mul_comm (Z * M * Z) σ,
        show σ * (Z * M * Z) = (σ * Z) * (M * Z) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (σ * Z) (M * Z)]
      simp only [Matrix.mul_assoc]
  unfold Jop
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, smul_eq_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, Complex.add_re]
  have h3 := Complex.abs_re_le_norm ((M * (σ * Z)).trace)
  have h4 := Complex.abs_re_le_norm ((M * (Z * σ)).trace)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  have := abs_add_le ((M * (σ * Z)).trace.re) ((M * (Z * σ)).trace.re)
  nlinarith

theorem term_le (ρ σ R Z W : Matrix d d ℂ) (ε : ℝ) (hσ : σ.PosSemidef) (hZ : Zᴴ = Z)
    (hJ : Jop σ Z = R) (hρR : (ρ - R).PosSemidef) (htr : (ρ - R).trace.re ≤ ε)
    (hW : W.PosSemidef ∧ (1 - W).PosSemidef) :
    ENNReal.ofReal (max ((W * ρ).trace.re - ε) 0) ^ 2 / ENNReal.ofReal (W * W * σ).trace.re ≤
      ENNReal.ofReal (R * Z).trace.re := by
  have hWh : Wᴴ = W := hW.1.1
  set b := (W * W * σ).trace.re with hbdef
  set N := (σ * Z * Z).trace.re with hNdef
  have hb0 : 0 ≤ b := by
    have h := trace_psd_mul_nonneg σ (Wᴴ * W) hσ (Matrix.posSemidef_conjTranspose_mul_self W)
    rw [hWh, Matrix.trace_mul_comm] at h
    exact h
  have hN0 : 0 ≤ N := by
    have h := trace_psd_mul_nonneg σ (Zᴴ * Z) hσ (Matrix.posSemidef_conjTranspose_mul_self Z)
    rw [hZ, ← Matrix.mul_assoc] at h
    exact h
  have hRZ : (R * Z).trace.re = N := by rw [← hJ, trace_jop_mul_re]
  have step1 : (W * ρ).trace.re - ε ≤ (W * R).trace.re := by
    have h := trace_psd_mul_nonneg (1 - W) (ρ - R) hW.2 hρR
    have e1 : ((1 - W) * (ρ - R)).trace.re = (ρ - R).trace.re - (W * ρ).trace.re + (W * R).trace.re := by
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      ring
    linarith
  have step2 : (W * R).trace.re ≤ Real.sqrt b * Real.sqrt N := by
    have := re_trace_jop_le W σ Z hσ hWh hZ
    rw [hJ] at this
    exact (le_abs_self _).trans this
  have hsb := Real.sqrt_nonneg b
  have hsN := Real.sqrt_nonneg N
  have ha : max ((W * ρ).trace.re - ε) 0 ≤ Real.sqrt b * Real.sqrt N :=
    max_le (step1.trans step2) (mul_nonneg hsb hsN)
  have ha0 : 0 ≤ max ((W * ρ).trace.re - ε) 0 := le_max_right _ _
  have hsq : max ((W * ρ).trace.re - ε) 0 ^ 2 ≤ b * N := by
    have := mul_le_mul ha ha ha0 (mul_nonneg hsb hsN)
    have e : Real.sqrt b * Real.sqrt N * (Real.sqrt b * Real.sqrt N) = b * N := by
      rw [show Real.sqrt b * Real.sqrt N * (Real.sqrt b * Real.sqrt N) =
        (Real.sqrt b * Real.sqrt b) * (Real.sqrt N * Real.sqrt N) by ring,
        Real.mul_self_sqrt hb0, Real.mul_self_sqrt hN0]
    nlinarith
  rw [hRZ]
  rcases eq_or_lt_of_le hb0 with hb | hb
  · have : max ((W * ρ).trace.re - ε) 0 = 0 := by
      have h2 : max ((W * ρ).trace.re - ε) 0 ^ 2 ≤ 0 := by rw [← hb] at hsq; simpa using hsq
      nlinarith
    rw [this]
    simp
  · rw [← ENNReal.ofReal_pow ha0, ← ENNReal.ofReal_div_of_pos hb]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hb]
    linarith

theorem povm_sum (ρ : Matrix d d ℂ) {n : ℕ} (M : Fin n → Matrix d d ℂ) (hM : IsPOVM M) :
    ∑ i, (M i * ρ).trace.re = ρ.trace.re := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hM.2, Matrix.one_mul]

theorem cD_two {ι : Type*} [Fintype ι] (p q : ι → ℝ) : cD 2 p q = ENNReal.log (cQ 2 p q) := by
  unfold cD
  norm_num

theorem cD2T_le (ρ σ R Z : Matrix d d ℂ) (ε : ℝ) (hρ : IsState ρ) (hσ : σ.PosSemidef) (hZ : Zᴴ = Z)
    (hJ : Jop σ Z = R) (hρR : (ρ - R).PosSemidef) (htr : (ρ - R).trace.re ≤ ε) {n : ℕ}
    (M : Fin n → Matrix d d ℂ) (hM : IsPOVM M) :
    cD2T ε (measMap M ρ) (measMap M σ) ≤ ENNReal.log (ENNReal.ofReal (σ * Z * Z).trace.re) := by
  set p := measMap M ρ with hpdef
  set q := measMap M σ with hqdef
  set p' : Fin n → ℝ := fun i => max ((M i * R).trace.re) 0 with hp'def
  have hle : ∀ i, (M i * R).trace.re ≤ p i := by
    intro i
    have h := trace_psd_mul_nonneg (M i) (ρ - R) (hM.1 i) hρR
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
    simp only [hpdef, measMap]
    linarith
  have hp0 : ∀ i, 0 ≤ p i := fun i => trace_psd_mul_nonneg (M i) ρ (hM.1 i) hρ.1
  have hp'le : ∀ i, p' i ≤ p i := fun i => max_le (hle i) (hp0 i)
  have hp'0 : ∀ i, 0 ≤ p' i := fun i => le_max_right _ _
  have hsum_p : ∑ i, p i = 1 := by
    simp only [hpdef, measMap]
    rw [povm_sum ρ M hM, hρ.2, Complex.one_re]
  have hsum_R : ∑ i, (M i * R).trace.re = R.trace.re := povm_sum R M hM
  have hmem : p' ∈ smoothSet ε p := by
    refine ⟨hp'0, ?_, ?_⟩
    · calc ∑ i, p' i ≤ ∑ i, p i := Finset.sum_le_sum (fun i _ => hp'le i)
        _ = 1 := hsum_p
    · unfold cPlusNorm
      have hnn : ∀ i, 0 ≤ (p - p') i := fun i => by simp only [Pi.sub_apply]; linarith [hp'le i]
      have habs : ∑ x, |(p - p') x| = ∑ x, (p - p') x :=
        Finset.sum_congr rfl (fun x _ => abs_of_nonneg (hnn x))
      have habs2 : |∑ x, (p - p') x| = ∑ x, (p - p') x := abs_of_nonneg (Finset.sum_nonneg (fun x _ => hnn x))
      rw [habs, habs2]
      have hb : ∑ x, (p - p') x ≤ ∑ x, (p x - (M x * R).trace.re) :=
        Finset.sum_le_sum (fun x _ => by simp only [Pi.sub_apply]; linarith [le_max_left ((M x * R).trace.re) 0])
      rw [Finset.sum_sub_distrib, hsum_p, hsum_R] at hb
      have : (ρ - R).trace.re = 1 - R.trace.re := by
        rw [Matrix.trace_sub, Complex.sub_re, hρ.2, Complex.one_re]
      linarith
  have h1 : cD2T ε p q ≤ cD 2 p' q := by
    unfold cD2T cSmoothInf
    exact iInf₂_le p' hmem
  refine h1.trans ?_
  rw [cD_two]
  apply ENNReal.log_le_log
  -- bound cQ
  set t : Fin n → ℝ := fun i => (M i * (Z * σ * Z)).trace.re with htdef
  have hZσZ : (Z * σ * Z).PosSemidef := by
    have := hσ.conjTranspose_mul_mul_same Z
    rwa [hZ] at this
  have ht0 : ∀ i, 0 ≤ t i := fun i => trace_psd_mul_nonneg (M i) _ (hM.1 i) hZσZ
  have hsum_t : ∑ i, t i = (σ * Z * Z).trace.re := by
    simp only [htdef]
    rw [povm_sum _ M hM, Matrix.trace_mul_comm (Z * σ) Z, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (Z * Z) σ, ← Matrix.mul_assoc]
  have hterm : ∀ i, (if p' i = 0 then (0 : ℝ≥0∞) else
      if q i = 0 then (if (1 : ℝ) < 2 then ⊤ else 0) else ENNReal.ofReal (p' i ^ (2 : ℝ) * q i ^ (1 - 2 : ℝ))) ≤
      ENNReal.ofReal (t i) := by
    intro i
    split_ifs with hp hq
    · exact zero_le
    · exfalso
      have hcs := cs_meas (M i) σ Z (hM.1 i) hσ hZ
      rw [hJ] at hcs
      have hqi : (M i * σ).trace.re = 0 := hq
      rw [hqi, Real.sqrt_zero, zero_mul] at hcs
      have : (M i * R).trace.re = 0 := abs_nonpos_iff.mp hcs
      apply hp
      simp only [hp'def, this, max_self]
    · exfalso; norm_num at *
    · apply ENNReal.ofReal_le_ofReal
      have hcs := cs_meas (M i) σ Z (hM.1 i) hσ hZ
      rw [hJ] at hcs
      have hq0 : 0 ≤ q i := trace_psd_mul_nonneg (M i) σ (hM.1 i) hσ
      have hqpos : 0 < q i := lt_of_le_of_ne hq0 (Ne.symm hq)
      have hp'pos : 0 < p' i := lt_of_le_of_ne (hp'0 i) (Ne.symm hp)
      have hp'eq : p' i = (M i * R).trace.re := by
        simp only [hp'def] at hp'pos ⊢
        rcases le_total ((M i * R).trace.re) 0 with h | h
        · rw [max_eq_right h] at hp'pos; linarith
        · exact max_eq_left h
      rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
      rw [← div_eq_mul_inv, div_le_iff₀ hqpos]
      have hsq : (M i * R).trace.re ^ 2 ≤ (Real.sqrt (q i) * Real.sqrt (t i)) ^ 2 := by
        have h0 : 0 ≤ (M i * R).trace.re := by rw [← hp'eq]; exact hp'0 i
        have := abs_le.mp hcs
        have hsn : 0 ≤ Real.sqrt (q i) * Real.sqrt (t i) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        exact pow_le_pow_left₀ h0 this.2 2
      rw [mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt (ht0 i)] at hsq
      rw [hp'eq]
      linarith
  unfold cQ
  calc ∑ x, (if p' x = 0 then (0 : ℝ≥0∞) else
        if q x = 0 then (if (1 : ℝ) < 2 then ⊤ else 0) else ENNReal.ofReal (p' x ^ (2 : ℝ) * q x ^ (1 - 2 : ℝ)))
      ≤ ∑ x, ENNReal.ofReal (t x) := Finset.sum_le_sum (fun i _ => hterm i)
    _ = ENNReal.ofReal (∑ x, t x) := (ENNReal.ofReal_sum_of_nonneg (fun i _ => ht0 i)).symm
    _ = ENNReal.ofReal (σ * Z * Z).trace.re := by rw [hsum_t]

theorem D2_ne_bot (ρ σ : Matrix d d ℂ) (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε : ℝ) (hε1 : ε < 1) :
    D2εM ε ρ σ ≠ ⊥ := by
  set c := σ.trace.re with hcdef
  have hc0 : 0 ≤ c := by
    have := trace_psd_mul_nonneg σ 1 hσ Matrix.PosSemidef.one
    rwa [Matrix.mul_one] at this
  set x : ℝ := (1 - ε) ^ 2 / (c + 1) with hxdef
  have hx : 0 < x := by
    have : 0 < 1 - ε := by linarith
    positivity
  set M : Fin 1 → Matrix d d ℂ := fun _ => 1 with hMdef
  have hM : IsPOVM M := ⟨fun _ => Matrix.PosSemidef.one, by simp [hMdef]⟩
  have hlow : ENNReal.log (ENNReal.ofReal x) ≤ cD2T ε (measMap M ρ) (measMap M σ) := by
    unfold cD2T cSmoothInf
    refine le_iInf₂ (fun p' hp' => ?_)
    rw [cD_two]
    apply ENNReal.log_le_log
    have hp0 : measMap M ρ 0 = 1 := by simp [measMap, hMdef, hρ.2]
    have hq0 : measMap M σ 0 = c := by simp [measMap, hMdef, hcdef]
    have hcoord := coord_le_cPlusNorm (measMap M ρ - p') 0
    have hp'0 : 1 - ε ≤ p' 0 := by
      have h2 := hp'.2.2
      simp only [Pi.sub_apply, hp0] at hcoord
      have := (abs_le.mp (hcoord.trans h2)).2
      linarith
    have hpos : 0 < p' 0 := by linarith
    unfold cQ
    rw [Fin.sum_univ_one, if_neg (ne_of_gt hpos), hq0]
    split_ifs with hc h12
    · simp
    · norm_num at h12
    · apply ENNReal.ofReal_le_ofReal
      rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two, hxdef]
      have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
      have h1 : (1 - ε) ^ 2 ≤ p' 0 ^ 2 := by
        have : 0 ≤ 1 - ε := by linarith
        exact pow_le_pow_left₀ this hp'0 2
      rw [← div_eq_mul_inv]
      calc (1 - ε) ^ 2 / (c + 1) ≤ p' 0 ^ 2 / (c + 1) := by gcongr
        _ ≤ p' 0 ^ 2 / c := by
          apply div_le_div_of_nonneg_left (sq_nonneg _) hcpos (by linarith)
  have hle : cD2T ε (measMap M ρ) (measMap M σ) ≤ D2εM ε ρ σ := by
    unfold D2εM measured
    exact le_iSup_of_le 1 (le_iSup_of_le M (le_iSup_of_le hM le_rfl))
  intro hbot
  have := hlow.trans hle
  rw [hbot, le_bot_iff, ENNReal.log_eq_bot_iff] at this
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr hx)) this

end L3

namespace L5

open TN L3
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- real diagonal matrix -/
noncomputable def dg (v : ι → ℝ) : Matrix ι ι ℂ := Matrix.diagonal (fun x => (v x : ℂ))

theorem dg_psd (v : ι → ℝ) (hv : ∀ x, 0 ≤ v x) : (dg v).PosSemidef := by
  unfold dg
  apply Matrix.PosSemidef.diagonal
  intro x
  show (0 : ℂ) ≤ (v x : ℂ)
  exact_mod_cast hv x

theorem dg_herm (v : ι → ℝ) : (dg v)ᴴ = dg v := by
  unfold dg
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext x; simp [Complex.conj_ofReal]

theorem dg_trace (v : ι → ℝ) : (dg v).trace.re = ∑ x, v x := by
  unfold dg
  rw [Matrix.trace_diagonal, Complex.re_sum]
  simp

theorem dg_sub (v w : ι → ℝ) : dg v - dg w = dg (v - w) := by
  unfold dg
  rw [Matrix.diagonal_sub]
  congr 1; funext x; simp

theorem jop_pair (σ A B : Matrix ι ι ℂ) : (Jop σ A * B).trace = (A * Jop σ B).trace := by
  unfold Jop
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add]
  congr 1
  have h1 : (σ * A * B).trace = (A * (B * σ)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm σ (A * B), Matrix.mul_assoc]
  have h2 : (A * σ * B).trace = (A * (σ * B)).trace := by rw [Matrix.mul_assoc]
  rw [h1, h2, add_comm]

theorem bures_eq (σ R Z : Matrix ι ι ℂ) (hZ : Z.IsHermitian) (hJ : Jop σ Z = R) :
    buresSq σ R = ENNReal.ofReal (R * Z).trace.re := by
  have hex : ∃ Z : Matrix ι ι ℂ, Z.IsHermitian ∧ Jop σ Z = R := ⟨Z, hZ, hJ⟩
  unfold buresSq
  rw [dif_pos hex]
  congr 1
  have hc := hex.choose_spec
  set Z' := hex.choose
  have hlin : Jop σ (Z' - Z) = 0 := by
    unfold Jop at hJ hc ⊢
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, smul_sub, hc.2, hJ, sub_self]
  have : (R * (Z' - Z)).trace = 0 := by
    rw [← hJ, jop_pair, hlin, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero] at this
  rw [this]

/-- the computational-basis POVM, indexed through `e` -/
noncomputable def basisPOVM (e : ι ≃ Fin (Fintype.card ι)) : Fin (Fintype.card ι) → Matrix ι ι ℂ :=
  fun j => Matrix.single (e.symm j) (e.symm j) 1

theorem basisPOVM_isPOVM (e : ι ≃ Fin (Fintype.card ι)) : IsPOVM (basisPOVM e) := by
  refine ⟨fun j => ?_, ?_⟩
  · have : basisPOVM e j = dg (Pi.single (e.symm j) 1) := by
      unfold basisPOVM dg
      ext a b
      simp only [Matrix.single_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab
        by_cases ha : e.symm j = a
        · subst ha; simp
        · simp [ha, Pi.single_apply, Ne.symm ha]
      · simp [hab]
        intro h1 h2; exact hab (h1.symm.trans h2)
    rw [this]
    apply dg_psd
    intro x; by_cases h : x = e.symm j <;> simp [Pi.single_apply, h]
  · unfold basisPOVM
    ext a b
    rw [Matrix.sum_apply]
    rw [show (∑ j, Matrix.single (e.symm j) (e.symm j) (1 : ℂ) a b) =
        ∑ i, Matrix.single i i (1 : ℂ) a b from Equiv.sum_comp e.symm (fun i => Matrix.single i i (1 : ℂ) a b)]
    simp only [Matrix.single_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [if_neg]
      rintro ⟨h1, h2⟩; exact hab (h1.symm.trans h2)

theorem measMap_basis (e : ι ≃ Fin (Fintype.card ι)) (v : ι → ℝ) :
    measMap (basisPOVM e) (dg v) = v ∘ e.symm := by
  funext j
  simp only [measMap, basisPOVM, dg, Function.comp_apply]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]

section Reindex

variable {n : ℕ} (e : ι ≃ Fin n)

theorem sum_comp_symm (f : ι → ℝ) : ∑ j, f (e.symm j) = ∑ i, f i := Equiv.sum_comp e.symm f

theorem cPlusNorm_comp (v : ι → ℝ) : cPlusNorm (v ∘ e.symm) = cPlusNorm v := by
  unfold cPlusNorm
  simp only [Function.comp_apply]
  rw [sum_comp_symm e v, sum_comp_symm e (fun i => |v i|)]

theorem mem_smoothSet_comp (ε : ℝ) (v x : ι → ℝ) :
    x ∘ e.symm ∈ smoothSet ε (v ∘ e.symm) ↔ x ∈ smoothSet ε v := by
  unfold smoothSet
  simp only [Set.mem_setOf_eq, Function.comp_apply]
  have h1 : (∀ j, 0 ≤ x (e.symm j)) ↔ ∀ i, 0 ≤ x i :=
    ⟨fun h i => by simpa using h (e i), fun h j => h _⟩
  have h2 : ∑ j, x (e.symm j) = ∑ i, x i := sum_comp_symm e x
  have h3 : v ∘ e.symm - x ∘ e.symm = (v - x) ∘ e.symm := rfl
  rw [h1, h2, h3, cPlusNorm_comp]

theorem cQ_comp (α : ℝ) (x w : ι → ℝ) : cQ α (x ∘ e.symm) (w ∘ e.symm) = cQ α x w := by
  unfold cQ
  exact Equiv.sum_comp e.symm (fun i => if x i = 0 then 0 else
    if w i = 0 then (if 1 < α then ⊤ else 0) else ENNReal.ofReal (x i ^ α * w i ^ (1 - α)))

theorem cDmax_comp (x w : ι → ℝ) : cDmax (x ∘ e.symm) (w ∘ e.symm) = cDmax x w := by
  unfold cDmax
  congr 1
  refine iInf_congr (fun lam => ?_)
  have : (∀ j, (x ∘ e.symm) j ≤ (lam : ℝ) * (w ∘ e.symm) j) ↔ ∀ i, x i ≤ (lam : ℝ) * w i :=
    ⟨fun h i => by simpa using h (e i), fun h j => h _⟩
  simp only [this]

theorem cD2T_comp (ε : ℝ) (v w : ι → ℝ) : cD2T ε (v ∘ e.symm) (w ∘ e.symm) = cD2T ε v w := by
  unfold cD2T cSmoothInf
  apply le_antisymm
  · refine le_iInf₂ (fun x hx => ?_)
    have := iInf₂_le (f := fun (y : Fin n → ℝ) (_ : y ∈ smoothSet ε (v ∘ e.symm)) => cD 2 y (w ∘ e.symm))
      (x ∘ e.symm) ((mem_smoothSet_comp e ε v x).mpr hx)
    unfold cD at this ⊢
    rwa [cQ_comp] at this
  · refine le_iInf₂ (fun y hy => ?_)
    have hy' : (y ∘ e) ∈ smoothSet ε v := by
      rw [← mem_smoothSet_comp e]
      have : (y ∘ e) ∘ e.symm = y := by funext j; simp
      rwa [this]
    have := iInf₂_le (f := fun (x : ι → ℝ) (_ : x ∈ smoothSet ε v) => cD 2 x w) (y ∘ e) hy'
    have hy2 : y = (y ∘ e) ∘ e.symm := by funext j; simp
    rw [hy2]
    unfold cD at this ⊢
    rwa [cQ_comp]

theorem cDmaxT_comp (ε : ℝ) (v w : ι → ℝ) : cDmaxT ε (v ∘ e.symm) (w ∘ e.symm) = cDmaxT ε v w := by
  unfold cDmaxT cSmoothInf
  apply le_antisymm
  · refine le_iInf₂ (fun x hx => ?_)
    have := iInf₂_le (f := fun (y : Fin n → ℝ) (_ : y ∈ smoothSet ε (v ∘ e.symm)) => cDmax y (w ∘ e.symm))
      (x ∘ e.symm) ((mem_smoothSet_comp e ε v x).mpr hx)
    rwa [cDmax_comp] at this
  · refine le_iInf₂ (fun y hy => ?_)
    have hy' : (y ∘ e) ∈ smoothSet ε v := by
      rw [← mem_smoothSet_comp e]
      have : (y ∘ e) ∘ e.symm = y := by funext j; simp
      rwa [this]
    have := iInf₂_le (f := fun (x : ι → ℝ) (_ : x ∈ smoothSet ε v) => cDmax x w) (y ∘ e) hy'
    have hy2 : y = (y ∘ e) ∘ e.symm := by funext j; simp
    rw [hy2, cDmax_comp]
    exact this

end Reindex

theorem posPart_le_cPlusNorm (v : ι → ℝ) : ∑ i, max (v i) 0 ≤ cPlusNorm v := by
  unfold cPlusNorm
  have h : ∀ i, max (v i) 0 = (v i + |v i|) / 2 := by
    intro i
    rcases le_total 0 (v i) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp only [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have := le_abs_self (∑ i, v i)
  linarith

theorem dg_jop (q z : ι → ℝ) : Jop (dg q) (dg z) = dg (fun i => q i * z i) := by
  unfold Jop dg
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with h
  · push_cast; ring
  · simp

theorem dg_trace_mul (r z : ι → ℝ) : (dg r * dg z).trace.re = ∑ i, r i * z i := by
  unfold dg
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

theorem dg_isState (p : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) : IsState (dg p) := by
  refine ⟨dg_psd p hp, ?_⟩
  unfold dg
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hp1, Complex.ofReal_one]

theorem cQ_top_of (x q : ι → ℝ) (i : ι) (hx : x i ≠ 0) (hq : q i = 0) : cQ 2 x q = ⊤ := by
  unfold cQ
  rw [ENNReal.sum_eq_top]
  exact ⟨i, Finset.mem_univ _, by rw [if_neg hx, if_pos hq, if_pos (by norm_num)]⟩

theorem primal_le_cQ (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (ε : ℝ) (p' : ι → ℝ)
    (hp' : p' ∈ smoothSet ε p) : primal (dg p) (dg q) ε ≤ cQ 2 p' q := by
  by_cases hbad : ∃ i, p' i ≠ 0 ∧ q i = 0
  · obtain ⟨i, h1, h2⟩ := hbad
    rw [cQ_top_of p' q i h1 h2]; exact le_top
  · push_neg at hbad
    set r : ι → ℝ := fun i => min (p' i) (p i) with hrdef
    set z : ι → ℝ := fun i => if q i = 0 then 0 else r i / q i with hzdef
    have hr0 : ∀ i, 0 ≤ r i := fun i => le_min (hp'.1 i) (hp i)
    have hqz : (fun i => q i * z i) = r := by
      funext i
      simp only [hzdef]
      split_ifs with h
      · have : p' i = 0 := by
          by_contra hne; exact absurd h (hbad i hne)
        simp only [hrdef, this, h, zero_mul]
        exact (min_eq_left (hp i)).symm
      · field_simp
    have hJ : Jop (dg q) (dg z) = dg r := by rw [dg_jop, hqz]
    have hdiff : dg p - dg r = dg (p - r) := dg_sub p r
    have hpr : ∀ i, 0 ≤ (p - r) i := fun i => by simp only [Pi.sub_apply]; linarith [min_le_right (p' i) (p i)]
    have hfeas : PrimalFeasible (dg p) ε (dg r) := by
      refine ⟨dg_herm r, ?_, ?_⟩
      · rw [hdiff]
        refine (plusNorm_psd_le _ (dg_psd _ hpr)).trans ?_
        rw [dg_trace]
        have hpos : ∀ i, (p - r) i = max ((p - p') i) 0 := by
          intro i
          simp only [Pi.sub_apply, hrdef]
          rcases le_total (p' i) (p i) with h | h
          · rw [min_eq_left h, max_eq_left (by linarith)]
          · rw [min_eq_right h, max_eq_right (by linarith)]; ring
        simp only [hpos]
        exact (posPart_le_cPlusNorm _).trans hp'.2.2
      · rw [hdiff]; exact dg_psd _ hpr
    have hb : buresSq (dg q) (dg r) = ENNReal.ofReal (∑ i, r i * z i) := by
      rw [bures_eq (dg q) (dg r) (dg z) (dg_herm z) hJ, dg_trace_mul]
    have h1 : primal (dg p) (dg q) ε ≤ buresSq (dg q) (dg r) := by
      unfold primal; exact iInf₂_le (dg r) hfeas
    refine h1.trans ?_
    rw [hb]
    have hrz0 : ∀ i, 0 ≤ r i * z i := by
      intro i; simp only [hzdef]; split_ifs with h
      · simp
      · exact mul_nonneg (hr0 i) (div_nonneg (hr0 i) (hq i))
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hrz0 i)]
    unfold cQ
    refine Finset.sum_le_sum (fun i _ => ?_)
    split_ifs with h1 h2 h3
    · have : r i = 0 := by simp only [hrdef, h1]; exact min_eq_left (hp i)
      simp [this]
    · exact absurd h2 (hbad i h1)
    · exact absurd h2 (hbad i h1)
    · simp only [hzdef, if_neg h2]
      apply ENNReal.ofReal_le_ofReal
      rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
      have hqpos : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm h2)
      have hrp : r i ≤ p' i := min_le_left _ _
      have : r i * (r i / q i) = r i ^ 2 / q i := by ring
      rw [this, ← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ hqpos.le
      exact pow_le_pow_left₀ (hr0 i) hrp 2

theorem cD2T_le_bures (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x)
    (ε : ℝ) (R : Matrix ι ι ℂ) (hR : PrimalFeasible (dg p) ε R) :
    cD2T ε p q ≤ ENNReal.log (buresSq (dg q) R) := by
  by_cases hex : ∃ Z : Matrix ι ι ℂ, Z.IsHermitian ∧ Jop (dg q) Z = R
  · obtain ⟨Z, hZ, hJ⟩ := hex
    rw [bures_eq (dg q) R Z hZ hJ]
    have hRZ : (R * Z).trace.re = (dg q * Z * Z).trace.re := by rw [← hJ, trace_jop_mul_re]
    rw [hRZ]
    set e := Fintype.equivFin ι
    have htr : (dg p - R).trace.re ≤ ε := (plusNorm_ge _).trans hR.2.1
    have h := cD2T_le (dg p) (dg q) R Z ε (dg_isState p hp hp1) (dg_psd q hq) hZ hJ hR.2.2 htr
      (basisPOVM e) (basisPOVM_isPOVM e)
    rw [measMap_basis, measMap_basis, cD2T_comp] at h
    exact h
  · unfold buresSq
    rw [dif_neg hex, ENNReal.log_top]
    exact le_top

theorem part1 (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (ε : ℝ) :
    cD2T ε p q = ENNReal.log (primal (dg p) (dg q) ε) := by
  apply le_antisymm
  · calc cD2T ε p q = ENNReal.log (EReal.exp (cD2T ε p q)) := (EReal.log_exp _).symm
      _ ≤ ENNReal.log (primal (dg p) (dg q) ε) := by
        apply ENNReal.log_le_log
        unfold primal
        refine le_iInf₂ (fun R hR => ?_)
        rw [← ENNReal.log_le_log_iff, EReal.log_exp]
        exact cD2T_le_bures p q hp hp1 hq ε R hR
  · unfold cD2T cSmoothInf
    refine le_iInf₂ (fun p' hp' => ?_)
    rw [cD_two]
    exact ENNReal.log_le_log (primal_le_cQ p q hp hq ε p' hp')

section Gamma

variable (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (ε γ : ℝ)

/-- the water-filled distribution -/
noncomputable def pg : ι → ℝ := fun x => if p x ≤ γ * q x then p x else γ * q x

include hp hq in
theorem pg_facts (hγ0 : 0 ≤ γ) (x : ι) :
    0 ≤ pg p q γ x ∧ pg p q γ x ≤ p x ∧ pg p q γ x ≤ γ * q x ∧ p x - pg p q γ x = max (p x - γ * q x) 0 := by
  unfold pg
  split_ifs with h
  · exact ⟨hp x, le_rfl, h, by rw [sub_self, max_eq_right (by linarith)]⟩
  · push_neg at h
    exact ⟨mul_nonneg hγ0 (hq x), h.le, le_rfl, by rw [max_eq_left (by linarith)]⟩

include hq in
theorem key_gamma (hγ : IsLeast {g : ℝ | 0 ≤ g ∧ ∑ x, max (p x - g * q x) 0 = ε} γ)
    (lam : ℝ) (hlam : 0 ≤ lam) (hsum : ∑ x, max (p x - lam * q x) 0 ≤ ε) : γ ≤ lam := by
  by_contra hlt
  push_neg at hlt
  have hge : ε ≤ ∑ x, max (p x - lam * q x) 0 := by
    rw [← hγ.1.2]
    refine Finset.sum_le_sum (fun x _ => max_le_max ?_ le_rfl)
    have := mul_le_mul_of_nonneg_right hlt.le (hq x)
    linarith
  have heq : ∑ x, max (p x - lam * q x) 0 = ε := le_antisymm hsum hge
  have := hγ.2 ⟨hlam, heq⟩
  linarith

include hq in
theorem cDmax_lower (hγ : IsLeast {g : ℝ | 0 ≤ g ∧ ∑ x, max (p x - g * q x) 0 = ε} γ) (hγpos : 0 < γ)
    (x : ι → ℝ) (hx : ∀ lam : ℝ, 0 ≤ lam → (∀ y, x y ≤ lam * q y) → ∑ y, max (p y - lam * q y) 0 ≤ ε) :
    ((Real.log γ : ℝ) : EReal) ≤ cDmax x q := by
  unfold cDmax
  rw [← ENNReal.log_ofReal_of_pos hγpos]
  apply ENNReal.log_le_log
  refine le_iInf₂ (fun lam hlam => ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  exact key_gamma p q hq ε γ hγ lam lam.2 (hx lam lam.2 hlam)

include hp hq in
theorem cDmax_pg (hγ : IsLeast {g : ℝ | 0 ≤ g ∧ ∑ x, max (p x - g * q x) 0 = ε} γ) (hγpos : 0 < γ) :
    cDmax (pg p q γ) q = ((Real.log γ : ℝ) : EReal) := by
  have hγ0 : 0 ≤ γ := hγ.1.1
  apply le_antisymm
  · unfold cDmax
    rw [← ENNReal.log_ofReal_of_pos hγpos]
    apply ENNReal.log_le_log
    have h := iInf₂_le (f := fun (lam : NNReal) (_ : ∀ y, pg p q γ y ≤ (lam : ℝ) * q y) => (lam : ℝ≥0∞))
      ⟨γ, hγ0⟩ (fun y => (pg_facts p q hp hq γ hγ0 y).2.2.1)
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hγ0]
    rfl
  · apply cDmax_lower p q hq ε γ hγ hγpos
    intro lam hlam hle
    rw [← hγ.1.2]
    refine Finset.sum_le_sum (fun y _ => ?_)
    have hf := pg_facts p q hp hq γ hγ0 y
    rw [← hf.2.2.2]
    exact max_le (by linarith [hle y]) (by linarith [hf.2.1])

include hq in
theorem cQ2_eq (x : ι → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxq : ∀ i, q i = 0 → x i = 0) :
    cQ 2 x q = ENNReal.ofReal (∑ i, if q i = 0 then 0 else x i ^ 2 / q i) := by
  have hnn : ∀ i, 0 ≤ (if q i = 0 then 0 else x i ^ 2 / q i) := by
    intro i; split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (hq i)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i)]
  unfold cQ
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hxi : x i = 0
  · rw [if_pos hxi]; split_ifs <;> simp [hxi]
  · have hqi : q i ≠ 0 := fun h => hxi (hxq i h)
    rw [if_neg hxi, if_neg hqi, if_neg hqi, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      Real.rpow_two, div_eq_mul_inv]

include hp hq in
theorem wf (hγ : IsLeast {g : ℝ | 0 ≤ g ∧ ∑ x, max (p x - g * q x) 0 = ε} γ)
    (p' : ι → ℝ) (hp' : p' ∈ smoothSet ε p) (hbad : ∀ i, q i = 0 → p' i = 0) :
    ∑ i, (if q i = 0 then 0 else pg p q γ i ^ 2 / q i) ≤ ∑ i, (if q i = 0 then 0 else p' i ^ 2 / q i) := by
  have hγ0 : 0 ≤ γ := hγ.1.1
  set m : ι → ℝ := fun i => if p i ≤ γ * q i then min (p' i - pg p q γ i) 0 else p' i - pg p q γ i with hmdef
  have hT : ∀ i, 2 * γ * m i ≤ (if q i = 0 then 0 else p' i ^ 2 / q i) - (if q i = 0 then 0 else pg p q γ i ^ 2 / q i) := by
    intro i
    have hf := pg_facts p q hp hq γ hγ0 i
    by_cases hqi : q i = 0
    · rw [if_pos hqi, if_pos hqi, sub_self]
      have hpg0 : pg p q γ i = 0 := by
        unfold pg; rw [hqi, mul_zero]; split_ifs with h
        · linarith [hp i]
        · rfl
      have hm0 : m i = 0 := by
        simp only [hmdef, hbad i hqi, hpg0, sub_zero, min_self]; split_ifs <;> rfl
      rw [hm0, mul_zero]
    · rw [if_neg hqi, if_neg hqi]
      have hqpos : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hqi)
      rw [← sub_div, le_div_iff₀ hqpos]
      have hsq : 2 * pg p q γ i * (p' i - pg p q γ i) ≤ p' i ^ 2 - pg p q γ i ^ 2 := by
        nlinarith [sq_nonneg (p' i - pg p q γ i)]
      have hc : 2 * γ * m i * q i ≤ 2 * pg p q γ i * (p' i - pg p q γ i) := by
        simp only [hmdef]
        split_ifs with h
        · have hpg : pg p q γ i = p i := by unfold pg; rw [if_pos h]
          rw [hpg] at hsq ⊢
          rcases le_total 0 (p' i - p i) with hd | hd
          · rw [min_eq_right hd, mul_zero, zero_mul]
            exact mul_nonneg (mul_nonneg (by norm_num) (hp i)) hd
          · rw [min_eq_left hd]
            nlinarith
        · have hpg : pg p q γ i = γ * q i := by unfold pg; rw [if_neg h]
          rw [hpg]
          nlinarith
      linarith
  have hS : 0 ≤ ∑ i, m i := by
    have h1 : ∑ i, max ((p - p') i) 0 ≤ ε := (posPart_le_cPlusNorm _).trans hp'.2.2
    have h2 : ∑ i, (p i - pg p q γ i) = ε := by
      rw [← hγ.1.2]
      exact Finset.sum_congr rfl (fun i _ => (pg_facts p q hp hq γ hγ0 i).2.2.2)
    have h3 : ∀ i, (p i - pg p q γ i) - m i ≤ max ((p - p') i) 0 := by
      intro i
      simp only [hmdef, Pi.sub_apply]
      split_ifs with h
      · have hpg : pg p q γ i = p i := by unfold pg; rw [if_pos h]
        rw [hpg]
        rcases le_total 0 (p' i - p i) with hd | hd
        · rw [min_eq_right hd]; simp only [sub_self, sub_zero]; exact le_max_right _ _
        · rw [min_eq_left hd]; rw [max_eq_left (by linarith)]; linarith
      · exact le_trans (by linarith) (le_max_left _ _)
    have h4 : ∑ i, ((p i - pg p q γ i) - m i) ≤ ∑ i, max ((p - p') i) 0 := Finset.sum_le_sum (fun i _ => h3 i)
    rw [Finset.sum_sub_distrib, h2] at h4
    linarith
  have hsum : 2 * γ * ∑ i, m i ≤ ∑ i, ((if q i = 0 then 0 else p' i ^ 2 / q i) -
      (if q i = 0 then 0 else pg p q γ i ^ 2 / q i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => hT i)
  rw [Finset.sum_sub_distrib] at hsum
  have : 0 ≤ 2 * γ * ∑ i, m i := mul_nonneg (mul_nonneg (by norm_num) hγ0) hS
  linarith

include hp hq in
theorem cD2T_pg (hγ : IsLeast {g : ℝ | 0 ≤ g ∧ ∑ x, max (p x - g * q x) 0 = ε} γ)
    (hp1 : ∑ x, p x = 1) : cD2T ε p q = cD 2 (pg p q γ) q := by
  have hγ0 : 0 ≤ γ := hγ.1.1
  have hmem : pg p q γ ∈ smoothSet ε p := by
    refine ⟨fun x => (pg_facts p q hp hq γ hγ0 x).1, ?_, ?_⟩
    · calc ∑ x, pg p q γ x ≤ ∑ x, p x := Finset.sum_le_sum (fun x _ => (pg_facts p q hp hq γ hγ0 x).2.1)
        _ = 1 := hp1
    · unfold cPlusNorm
      have hnn : ∀ x, 0 ≤ (p - pg p q γ) x := fun x => by
        simp only [Pi.sub_apply]; linarith [(pg_facts p q hp hq γ hγ0 x).2.1]
      rw [Finset.sum_congr rfl (fun x _ => abs_of_nonneg (hnn x)),
        abs_of_nonneg (Finset.sum_nonneg (fun x _ => hnn x))]
      have h2 : ∑ x, (p - pg p q γ) x = ε := by
        rw [← hγ.1.2]
        exact Finset.sum_congr rfl (fun x _ => (pg_facts p q hp hq γ hγ0 x).2.2.2)
      rw [h2]; linarith
  apply le_antisymm
  · unfold cD2T cSmoothInf
    exact iInf₂_le _ hmem
  · unfold cD2T cSmoothInf
    refine le_iInf₂ (fun p' hp' => ?_)
    rw [cD_two, cD_two]
    apply ENNReal.log_le_log
    by_cases hbad : ∃ i, p' i ≠ 0 ∧ q i = 0
    · obtain ⟨i, h1, h2⟩ := hbad
      rw [cQ_top_of p' q i h1 h2]; exact le_top
    · push_neg at hbad
      have hbad' : ∀ i, q i = 0 → p' i = 0 := fun i hqi => by
        by_contra h; exact absurd hqi (hbad i h)
      have hpg0 : ∀ i, q i = 0 → pg p q γ i = 0 := by
        intro i hqi
        unfold pg; rw [hqi, mul_zero]; split_ifs with h
        · linarith [hp i]
        · rfl
      rw [cQ2_eq q hq _ (fun i => (pg_facts p q hp hq γ hγ0 i).1) hpg0, cQ2_eq q hq p' hp'.1 hbad']
      exact ENNReal.ofReal_le_ofReal (wf p q hp hq ε γ hγ p' hp' hbad')

theorem measMap_dg_sub {n : ℕ} (M : Fin n → Matrix ι ι ℂ) (u v : ι → ℝ) (j : Fin n) :
    measMap M (dg u) j - measMap M (dg v) j = measMap M (dg (u - v)) j := by
  simp only [measMap]
  rw [← dg_sub, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

theorem measMap_dg_smul {n : ℕ} (M : Fin n → Matrix ι ι ℂ) (c : ℝ) (u : ι → ℝ) (j : Fin n) :
    measMap M (dg (fun x => c * u x)) j = c * measMap M (dg u) j := by
  simp only [measMap, dg]
  have : Matrix.diagonal (fun x => ((c * u x : ℝ) : ℂ)) = (c : ℂ) • Matrix.diagonal (fun x => (u x : ℂ)) := by
    ext a b; simp [Matrix.diagonal_apply]
  rw [this, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

include hp hq in
theorem Dmax_eq (hγ : IsLeast {g : ℝ | 0 ≤ g ∧ ∑ x, max (p x - g * q x) 0 = ε} γ) (hγpos : 0 < γ)
    (hp1 : ∑ x, p x = 1) : ((Real.log γ : ℝ) : EReal) = DmaxεM ε (dg p) (dg q) := by
  have hγ0 : 0 ≤ γ := hγ.1.1
  apply le_antisymm
  · -- lower bound via the computational basis
    set e := Fintype.equivFin ι
    have h1 : ((Real.log γ : ℝ) : EReal) ≤ cDmaxT ε p q := by
      unfold cDmaxT cSmoothInf
      refine le_iInf₂ (fun p' hp' => ?_)
      apply cDmax_lower p q hq ε γ hγ hγpos
      intro lam _ hle
      refine le_trans ?_ ((posPart_le_cPlusNorm (p - p')).trans hp'.2.2)
      exact Finset.sum_le_sum (fun y _ => max_le_max (by simp only [Pi.sub_apply]; linarith [hle y]) le_rfl)
    refine h1.trans ?_
    rw [← cDmaxT_comp e, ← measMap_basis e p, ← measMap_basis e q]
    unfold DmaxεM measured
    exact le_iSup_of_le _ (le_iSup_of_le (basisPOVM e) (le_iSup_of_le (basisPOVM_isPOVM e) le_rfl))
  · unfold DmaxεM measured
    refine iSup_le (fun n => iSup_le (fun M => iSup_le (fun hM => ?_)))
    set p'' := measMap M (dg (pg p q γ)) with hp''
    have hpg0 : ∀ x, 0 ≤ pg p q γ x := fun x => (pg_facts p q hp hq γ hγ0 x).1
    have hdiff0 : ∀ x, 0 ≤ (p - pg p q γ) x := fun x => by
      simp only [Pi.sub_apply]; linarith [(pg_facts p q hp hq γ hγ0 x).2.1]
    have hmem : p'' ∈ smoothSet ε (measMap M (dg p)) := by
      refine ⟨fun j => trace_psd_mul_nonneg (M j) _ (hM.1 j) (dg_psd _ hpg0), ?_, ?_⟩
      · simp only [hp'', measMap]
        rw [povm_sum _ M hM, dg_trace]
        calc ∑ x, pg p q γ x ≤ ∑ x, p x := Finset.sum_le_sum (fun x _ => (pg_facts p q hp hq γ hγ0 x).2.1)
          _ = 1 := hp1
      · have hv : measMap M (dg p) - p'' = measMap M (dg (p - pg p q γ)) := by
          funext j; simp only [Pi.sub_apply, hp'']; exact measMap_dg_sub M p _ j
        rw [hv]
        unfold cPlusNorm
        have hnn : ∀ j, 0 ≤ measMap M (dg (p - pg p q γ)) j :=
          fun j => trace_psd_mul_nonneg (M j) _ (hM.1 j) (dg_psd _ hdiff0)
        rw [Finset.sum_congr rfl (fun j _ => abs_of_nonneg (hnn j)),
          abs_of_nonneg (Finset.sum_nonneg (fun j _ => hnn j))]
        have hs : ∑ j, measMap M (dg (p - pg p q γ)) j = ε := by
          simp only [measMap]
          rw [povm_sum _ M hM, dg_trace, ← hγ.1.2]
          exact Finset.sum_congr rfl (fun x _ => (pg_facts p q hp hq γ hγ0 x).2.2.2)
        rw [hs]; linarith
    have h1 : cDmaxT ε (measMap M (dg p)) (measMap M (dg q)) ≤ cDmax p'' (measMap M (dg q)) := by
      unfold cDmaxT cSmoothInf; exact iInf₂_le _ hmem
    refine h1.trans ?_
    unfold cDmax
    rw [← ENNReal.log_ofReal_of_pos hγpos]
    apply ENNReal.log_le_log
    have hcond : ∀ j, p'' j ≤ ((⟨γ, hγ0⟩ : NNReal) : ℝ) * measMap M (dg q) j := by
      intro j
      show measMap M (dg (pg p q γ)) j ≤ γ * measMap M (dg q) j
      rw [← measMap_dg_smul]
      have hw : ∀ x, 0 ≤ ((fun x => γ * q x) - pg p q γ) x := fun x => by
        simp only [Pi.sub_apply]; linarith [(pg_facts p q hp hq γ hγ0 x).2.2.1]
      have := trace_psd_mul_nonneg (M j) _ (hM.1 j) (dg_psd _ hw)
      have e2 := measMap_dg_sub M (fun x => γ * q x) (pg p q γ) j
      simp only [measMap] at e2 this ⊢
      linarith
    have h := iInf₂_le (f := fun (lam : NNReal) (_ : ∀ y, p'' y ≤ (lam : ℝ) * measMap M (dg q) y) =>
      (lam : ℝ≥0∞)) ⟨γ, hγ0⟩ hcond
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hγ0]
    rfl

end Gamma

end L5

/-- **Lemma 5** (Classical case; Regula–Tomamichel, arXiv:2603.04493v5, Lemma 5, p. 16). Let `p` be
a probability distribution and `q` a nonnegative distribution on a finite alphabet, `ε ∈ [0, 1)`,
both identified with diagonal operators. Then

* (51) `D_2^{ε,T}(p‖q) = log Primal(p, q, ε)`;
* (52) for `γ` the least `γ ≥ 0` with `E_γ(p‖q) = Tr(p - γq)₊ = ε`, and
  `p'(x) = p(x)` if `p(x) ≤ γ q(x)`, `p'(x) = γ q(x)` if `p(x) > γ q(x)`:
  `D_2^{ε,T}(p‖q) = D_2(p'‖q)` and `log γ = D_max^{ε,𝕄}(p‖q) = D_max(p'‖q)`.

(Such a `γ` exists exactly when `Σ_{x : q(x) = 0} p(x) ≤ ε`; otherwise the second part is vacuous and
`D_2^{ε,T}(p‖q) = ∞`.) -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    cD2T ε p q =
        ENNReal.log (primal (diagonal fun x => (p x : ℂ)) (diagonal fun x => (q x : ℂ)) ε) ∧
      ∀ γ : ℝ, IsLeast {g : ℝ | 0 ≤ g ∧ ∑ x, max (p x - g * q x) 0 = ε} γ →
        cD2T ε p q = cD 2 (fun x => if p x ≤ γ * q x then p x else γ * q x) q ∧
        ((Real.log γ : ℝ) : EReal) =
          DmaxεM ε (diagonal fun x => (p x : ℂ)) (diagonal fun x => (q x : ℂ)) ∧
        ((Real.log γ : ℝ) : EReal) =
          cDmax (fun x => if p x ≤ γ * q x then p x else γ * q x) q
:= by
  refine ⟨L5.part1 p q hp hp1 hq ε, fun γ hγ => ?_⟩
  have hγ0 : 0 ≤ γ := hγ.1.1
  have hγpos : 0 < γ := by
    rcases eq_or_lt_of_le hγ0 with h | h
    · exfalso
      have h2 := hγ.1.2
      rw [← h] at h2
      simp only [zero_mul, sub_zero] at h2
      have : ∑ x, max (p x) 0 = 1 := by
        rw [← hp1]; exact Finset.sum_congr rfl (fun x _ => max_eq_left (hp x))
      linarith
    · exact h
  refine ⟨L5.cD2T_pg p q hp hq ε γ hγ hp1, L5.Dmax_eq p q hp hq ε γ hγ hγpos hp1, ?_⟩
  exact (L5.cDmax_pg p q hp hq ε γ hγ hγpos).symm
