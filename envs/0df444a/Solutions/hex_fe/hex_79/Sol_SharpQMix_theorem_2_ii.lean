-- Prove2me | solution 1 for SharpQMix.theorem_2_ii
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:50:10.126524+00:00
-- url     : https://prove2.me/submissions/26dcb10a-6b41-45cc-9e8d-7215e1352b97

import Mathlib
import Definitions.hex_3d.hex_7a.Def_FuchsThesis_Holevo_vnEntropy
import Definitions.hex_9f.hex_09.Def_SharpQMix_Family17
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_7a.hex_50.Def_SharpQMix_Rates
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_66.hex_ac.Thm_SharpQMix_eq_16
import Theorems.hex_db.hex_49.Thm_SharpQMix_eq_17_19

open scoped Matrix ComplexOrder MatrixOrder

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The functional calculus of a Hermitian matrix in its eigenbasis. -/
lemma cfc_diag (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) :
    cfc g X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun k => ((g (hX.eigenvalues k) : ℝ) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hX.cfc_eq g]
  simp [Matrix.IsHermitian.cfc, Function.comp_def]

lemma spec_diag (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun k => ((hX.eigenvalues k : ℝ) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hX.spectral_theorem]
  simp [Function.comp_def]

lemma trace_conj (U D : Matrix n n ℂ) (hU : star U * U = 1) :
    (U * D * star U).trace = D.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma trace_cfc (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) :
    (cfc g X).trace = ∑ i, ((g (hX.eigenvalues i) : ℝ) : ℂ) := by
  rw [cfc_diag X hX g, trace_conj _ _ (Unitary.star_mul_self_of_mem (hX.eigenvectorUnitary).prop),
    Matrix.trace_diagonal]


end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

lemma integrableOn_inv_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => (a + max r 0)⁻¹ * (b + max r 0)⁻¹) (Set.Ioi 0) := by
  set m := min a b with hm
  have hm0 : 0 < m := lt_min ha hb
  have hg : IntegrableOn (fun r : ℝ => ((m + r) ^ 2)⁻¹) (Set.Ioi 0) := by
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun r : ℝ => -(m + r)⁻¹) (((m + x) ^ 2)⁻¹) x := by
      intro x hx
      have hx0 : (0 : ℝ) ≤ x := hx
      have hne : m + x ≠ 0 := by positivity
      have h := (((hasDerivAt_id x).const_add m).inv hne).neg
      refine h.congr_deriv ?_
      simp only [id]
      field_simp
    refine integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ => by positivity) (l := 0) ?_
    have : Tendsto (fun r : ℝ => m + r) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp this).neg
  refine hg.mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by
      refine Continuous.mul ?_ ?_
      · exact Continuous.inv₀ (by fun_prop) (fun r => by have := le_max_right r 0; positivity)
      · exact Continuous.inv₀ (by fun_prop) (fun r => by have := le_max_right r 0; positivity)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : (0 : ℝ) < r := hr
    rw [max_eq_left hr0.le, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [pow_two, mul_inv]
    have h1 : (a + r)⁻¹ ≤ (m + r)⁻¹ := by
      apply inv_anti₀ (by positivity); have := min_le_left a b; linarith
    have h2 : (b + r)⁻¹ ≤ (m + r)⁻¹ := by
      apply inv_anti₀ (by positivity); have := min_le_right a b; linarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)


end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma eig_nonneg_of_psd (X : Matrix n n ℂ) (hX : X.PosSemidef) (k : n) :
    0 ≤ hX.1.eigenvalues k := hX.eigenvalues_nonneg k

lemma sum_eig_eq_trace (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    ∑ k, hX.eigenvalues k = X.trace.re := by
  rw [hX.trace_eq_sum_eigenvalues]
  simp [Complex.re_sum]

lemma eig_le_one_of_density (X : Matrix n n ℂ) (hX : X.PosSemidef) (h1 : X.trace = 1) (k : n) :
    hX.1.eigenvalues k ≤ 1 := by
  have hs := sum_eig_eq_trace X hX.1
  rw [h1, Complex.one_re] at hs
  rw [← hs]
  exact Finset.single_le_sum (f := fun k => hX.1.eigenvalues k) (fun j _ => hX.eigenvalues_nonneg j)
    (Finset.mem_univ k)

/-- `(X + r)⁻¹` in the eigenbasis. -/
lemma inv_shift_diag (X : Matrix n n ℂ) (hX : X.PosSemidef) (r : ℝ) (hr : 0 < r) :
    (X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ =
      (hX.1.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun k => (((hX.1.eigenvalues k + r)⁻¹ : ℝ) : ℂ)) *
          star (hX.1.eigenvectorUnitary : Matrix n n ℂ) := by
  set U := (hX.1.eigenvectorUnitary : Matrix n n ℂ)
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem (hX.1.eigenvectorUnitary).prop
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem (hX.1.eigenvectorUnitary).prop
  have hpos : ∀ k, 0 < hX.1.eigenvalues k + r := fun k => by
    have := hX.eigenvalues_nonneg k; linarith
  apply Matrix.inv_eq_right_inv
  have hXd := spec_diag X hX.1
  have e : X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
      U * Matrix.diagonal (fun k => ((hX.1.eigenvalues k + r : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hXd]
    have : Matrix.diagonal (fun k => ((hX.1.eigenvalues k + r : ℝ) : ℂ)) =
        Matrix.diagonal (fun k => ((hX.1.eigenvalues k : ℝ) : ℂ)) +
          ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hU2]
  rw [e]
  have : U * Matrix.diagonal (fun k => ((hX.1.eigenvalues k + r : ℝ) : ℂ)) * star U *
      (U * Matrix.diagonal (fun k => (((hX.1.eigenvalues k + r)⁻¹ : ℝ) : ℂ)) * star U) =
      U * (Matrix.diagonal (fun k => ((hX.1.eigenvalues k + r : ℝ) : ℂ)) *
        Matrix.diagonal (fun k => (((hX.1.eigenvalues k + r)⁻¹ : ℝ) : ℂ))) * star U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
  rw [this, Matrix.diagonal_mul_diagonal]
  have hd : (fun k => ((hX.1.eigenvalues k + r : ℝ) : ℂ) * (((hX.1.eigenvalues k + r)⁻¹ : ℝ) : ℂ)) =
      fun _ => (1 : ℂ) := by
    funext k
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hpos k).ne', Complex.ofReal_one]
  rw [hd, show (Matrix.diagonal fun _ : n => (1 : ℂ)) = 1 from rfl, Matrix.mul_one, hU2]

lemma trace_inv_shift (X : Matrix n n ℂ) (hX : X.PosSemidef) (r : ℝ) (hr : 0 < r) :
    ((X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹).trace.re = ∑ k, (hX.1.eigenvalues k + r)⁻¹ := by
  have hU1 : star (hX.1.eigenvectorUnitary : Matrix n n ℂ) *
      (hX.1.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (hX.1.eigenvectorUnitary).prop
  rw [inv_shift_diag X hX r hr, trace_conj _ _ hU1, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl (fun k _ => Complex.ofReal_re _)

/-- the scalar layer function `x/(1+r) − 1 + r/(x+r)` -/
noncomputable def psi (r x : ℝ) : ℝ := x / (1 + r) - 1 + r / (x + r)

lemma psi_eq (r x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) :
    psi r x = x * (x - 1) * ((1 + r)⁻¹ * (x + r)⁻¹) := by
  unfold psi
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < x + r := by linarith
  field_simp
  ring

lemma integrable_psi (x : ℝ) (hx : 0 ≤ x) : IntegrableOn (fun r => psi r x) (Set.Ioi 0) := by
  rcases hx.eq_or_lt with h | h
  · subst h
    refine (integrableOn_zero).congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : (0 : ℝ) < r := hr
    simp [psi, hr0.ne']
  · have hi : IntegrableOn (fun r : ℝ => x * (x - 1) * ((1 + max r 0)⁻¹ * (x + max r 0)⁻¹))
        (Set.Ioi 0) := (integrableOn_inv_mul 1 x one_pos h).const_mul (x * (x - 1))
    refine hi.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : (0 : ℝ) < r := hr
    rw [psi_eq r x hr0 h.le]
    simp only [max_eq_left hr0.le]

/-- `∫₀^∞ ψ_r(x) dr = x log x`. -/
lemma integral_psi (x : ℝ) (hx : 0 ≤ x) : ∫ r in Set.Ioi 0, psi r x = x * Real.log x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp only [zero_mul]
    refine (setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) (fun r hr => ?_)).trans
      (by simp)
    have hr0 : (0 : ℝ) < r := hr
    simp [psi, hr0.ne']
  · set g : ℝ → ℝ := fun r => x * (Real.log (1 + r) - Real.log (x + r)) with hg
    have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt g (psi r x) r := by
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      have h1 : (1 + r) ≠ 0 := by linarith
      have h2 : (x + r) ≠ 0 := by linarith
      have d1 := ((hasDerivAt_id r).const_add 1).log h1
      have d2 := ((hasDerivAt_id r).const_add x).log h2
      have := (d1.sub d2).const_mul x
      refine this.congr_deriv ?_
      rw [psi_eq r x hr0 h.le]
      simp only [id]
      field_simp
      ring
    have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
      apply ContinuousAt.continuousWithinAt
      have c1 : ContinuousAt (fun r : ℝ => Real.log (1 + r)) 0 :=
        (continuousAt_const.add continuousAt_id).log (by norm_num)
      have c2 : ContinuousAt (fun r : ℝ => Real.log (x + r)) 0 :=
        (continuousAt_const.add continuousAt_id).log (by simp; linarith)
      exact continuousAt_const.mul (c1.sub c2)
    have hlim : Tendsto g atTop (𝓝 0) := by
      have hq : Tendsto (fun r : ℝ => 1 + (1 - x) / (x + r)) atTop (𝓝 1) := by
        have : Tendsto (fun r : ℝ => (1 - x) / (x + r)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
        simpa using this.const_add 1
      have hl : Tendsto (fun r : ℝ => Real.log (1 + (1 - x) / (x + r))) atTop (𝓝 0) := by
        have := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
        rw [Real.log_one] at this
        exact this
      have h2 := hl.const_mul x
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      simp only [hg]
      congr 1
      have h1 : (0 : ℝ) < 1 + r := by linarith
      have h3 : (0 : ℝ) < x + r := by linarith
      rw [← Real.log_div h1.ne' h3.ne']
      congr 1
      field_simp
      ring
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (integrable_psi x h.le) hlim]
    simp [hg]

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

/-- the integrand of the entropy representation -/
noncomputable def Fr (X : Matrix n n ℂ) (r : ℝ) : ℝ :=
  X.trace.re / (1 + r) - (Fintype.card n : ℝ) +
    r * ((X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹).trace.re

lemma Fr_eq (X : Matrix n n ℂ) (hX : X.PosSemidef) (r : ℝ) (hr : 0 < r) :
    Fr X r = ∑ k, psi r (hX.1.eigenvalues k) := by
  unfold Fr psi
  rw [trace_inv_shift X hX r hr, ← sum_eig_eq_trace X hX.1, Finset.sum_div, Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp only [div_eq_mul_inv]

lemma vnEntropy_eq (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    FuchsThesis.Holevo.vnEntropy X = -∫ r in Set.Ioi 0, Fr X r := by
  unfold FuchsThesis.Holevo.vnEntropy FuchsThesis.Holevo.eigval
  rw [dif_pos hX.1]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => Fr_eq X hX r hr)]
  rw [integral_finsetSum _ (fun k _ => integrable_psi _ (hX.eigenvalues_nonneg k))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_psi _ (hX.eigenvalues_nonneg k), Real.negMulLog]
  ring

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `‖A k l‖² ≤ A k k · A l l` for `A ≥ 0`. -/
lemma psd_entry_sq_le (A : Matrix n n ℂ) (hA : A.PosSemidef) (k l : n) :
    ‖A k l‖ ^ 2 ≤ (A k k).re * (A l l).re := by
  have h0 : 0 ≤ A := hA.nonneg
  set S := CFC.sqrt A with hS
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A h0
  have hSh : Sᴴ = S := by
    have : IsSelfAdjoint S := (CFC.sqrt_nonneg A).isSelfAdjoint
    rw [← Matrix.star_eq_conjTranspose]; exact this.star_eq
  have hsym : ∀ a b, S b a = star (S a b) := by
    intro a b
    conv_lhs => rw [← hSh]
    rfl
  have hkk : (A k k).re = ∑ j, ‖S k j‖ ^ 2 := by
    rw [← hSS, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hsym k j, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hll : (A l l).re = ∑ j, ‖S j l‖ ^ 2 := by
    rw [← hSS, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hsym j l, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have h1 : ‖A k l‖ ≤ ∑ j, ‖S k j‖ * ‖S j l‖ := by
    rw [← hSS, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_mul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖S k j‖) (fun j => ‖S j l‖)
  rw [hkk, hll]
  calc ‖A k l‖ ^ 2 ≤ (∑ j, ‖S k j‖ * ‖S j l‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma unitary_entry_le (U : Matrix n n ℂ) (hU : star U * U = 1) (i j : n) : ‖U i j‖ ≤ 1 := by
  have h : (star U * U) j j = 1 := by rw [hU]; simp
  rw [Matrix.mul_apply] at h
  have h2 : ∑ a, ‖U a j‖ ^ 2 = 1 := by
    have := congrArg Complex.re h
    rw [Complex.re_sum] at this
    simp only [Matrix.star_apply, Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h3 : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun a => ‖U a j‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j)]

/-- entries of a unitary conjugate are bounded by the entrywise `ℓ¹` norm -/
lemma conj_entry_le (U H : Matrix n n ℂ) (hU : star U * U = 1) (k l : n) :
    ‖(star U * H * U) k l‖ ≤ ∑ a, ∑ b, ‖H a b‖ := by
  have e : (star U * H * U) k l = ∑ a, ∑ b, star (U a k) * H a b * U b l := by
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun b _ => ?_))))
  rw [norm_mul, norm_mul, norm_star]
  have h1 := unitary_entry_le U hU a k
  have h2 := unitary_entry_le U hU b l
  have h3 := norm_nonneg (H a b)
  calc ‖U a k‖ * ‖H a b‖ * ‖U b l‖ ≤ 1 * ‖H a b‖ * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) h2 (norm_nonneg _) (by positivity)
    _ = ‖H a b‖ := by ring

/-- the scalar estimate `|(λ+r)⁻² − (1+r)⁻²| √λ ≤ 2 / (r √r (1+r))` for `λ ∈ [0,1]` -/
lemma scalar_dom (lam r : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hr : 0 < r) :
    |((lam + r) ^ 2)⁻¹ - ((1 + r) ^ 2)⁻¹| * Real.sqrt lam ≤
      2 / (r * Real.sqrt r * (1 + r)) := by
  have hlr : 0 < lam + r := by linarith
  have h1r : 0 < 1 + r := by linarith
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hdiff : |((lam + r) ^ 2)⁻¹ - ((1 + r) ^ 2)⁻¹| ≤ 2 / ((lam + r) ^ 2 * (1 + r)) := by
    have e : ((lam + r) ^ 2)⁻¹ - ((1 + r) ^ 2)⁻¹ =
        (1 - lam) * (1 + lam + 2 * r) / ((lam + r) ^ 2 * (1 + r) ^ 2) := by
      field_simp
      ring
    rw [e, abs_of_nonneg (by apply div_nonneg <;> [apply mul_nonneg <;> linarith; positivity])]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 - lam) * (1 + lam + 2 * r) ≤ 2 * (1 + r) := by nlinarith
    have h4 : 0 < (lam + r) ^ 2 * (1 + r) := by positivity
    nlinarith
  have hsq : Real.sqrt lam * (r * Real.sqrt r) ≤ (lam + r) ^ 2 := by
    have a1 : Real.sqrt lam ≤ Real.sqrt (lam + r) := Real.sqrt_le_sqrt (by linarith)
    have a2 : Real.sqrt r ≤ Real.sqrt (lam + r) := Real.sqrt_le_sqrt (by linarith)
    have a3 : r ≤ lam + r := by linarith
    have a4 : Real.sqrt (lam + r) * Real.sqrt (lam + r) = lam + r := Real.mul_self_sqrt hlr.le
    have b1 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
    calc Real.sqrt lam * (r * Real.sqrt r) ≤ Real.sqrt (lam + r) * ((lam + r) * Real.sqrt (lam + r)) := by
          apply mul_le_mul a1 (mul_le_mul a3 a2 hsr.le hlr.le) (by positivity) (Real.sqrt_nonneg _)
      _ = (lam + r) ^ 2 := by nlinarith [a4]
  calc |((lam + r) ^ 2)⁻¹ - ((1 + r) ^ 2)⁻¹| * Real.sqrt lam
      ≤ 2 / ((lam + r) ^ 2 * (1 + r)) * Real.sqrt lam :=
        mul_le_mul_of_nonneg_right hdiff (Real.sqrt_nonneg _)
    _ ≤ 2 / (r * Real.sqrt r * (1 + r)) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < 2 * (1 + r) := by positivity
        nlinarith [hsq]

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_conjD_mul (U X : Matrix n n ℂ) (d : n → ℂ) :
    (U * Matrix.diagonal d * star U * X).trace = ∑ k, d k * (star U * X * U) k k := by
  rw [show U * Matrix.diagonal d * star U * X = U * (Matrix.diagonal d * star U * X) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm U]
  rw [show Matrix.diagonal d * star U * X * U = Matrix.diagonal d * (star U * X * U) by
    simp only [Matrix.mul_assoc]]
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- the key domination estimate for the derivative of the entropy integrand -/
lemma dom_bound (ω A H : Matrix n n ℂ) (hω : ω.PosSemidef) (hω1 : ω.trace = 1)
    (hA : A.PosSemidef) (hωA : (ω - A).PosSemidef) (r : ℝ) (hr : 0 < r) :
    ‖((ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ * (Complex.I • (H * A - A * H)) *
        (ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹).trace‖ ≤
      4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖) / (r * Real.sqrt r * (1 + r)) := by
  set U := (hω.1.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set lam := hω.1.eigenvalues with hlam
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem (hω.1.eigenvectorUnitary).prop
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem (hω.1.eigenvectorUnitary).prop
  set h := ∑ a, ∑ b, ‖H a b‖ with hh
  set c : ℝ := ((1 + r) ^ 2)⁻¹ with hc
  set M := Complex.I • (H * A - A * H) with hM
  set R := (ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ with hR
  have hRd : R = U * Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) * star U :=
    inv_shift_diag ω hω r hr
  have htrM : M.trace = 0 := by
    rw [hM, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H A, sub_self, smul_zero]
  -- `tr(RMR) = Σ_k ((λ_k+r)⁻² − c) (U⋆MU)_kk`
  have hQ : (R * M * R).trace =
      ∑ k, ((((lam k + r) ^ 2)⁻¹ - c : ℝ) : ℂ) * (star U * M * U) k k := by
    have h1 : (R * M * R).trace = (R * R * M).trace := by
      rw [Matrix.trace_mul_comm (R * M) R, Matrix.mul_assoc]
    have h2 : R * R = U * Matrix.diagonal (fun k => ((((lam k + r) ^ 2)⁻¹ : ℝ) : ℂ)) * star U := by
      rw [hRd]
      have : U * Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) * star U *
          (U * Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) * star U) =
          U * (Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) *
            Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ))) * star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
      rw [this, Matrix.diagonal_mul_diagonal]
      congr 3
      funext k
      rw [← Complex.ofReal_mul, pow_two, mul_inv]
    have h3 : (star U * M * U).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul, htrM]
    rw [h1, h2, trace_conjD_mul]
    have h4 : ∑ k, ((c : ℝ) : ℂ) * (star U * M * U) k k = 0 := by
      rw [← Finset.mul_sum]
      have : ∑ k, (star U * M * U) k k = (star U * M * U).trace := rfl
      rw [this, h3, mul_zero]
    rw [← sub_zero (∑ k, _), ← h4, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    push_cast
    ring
  -- conjugated data
  set H' := star U * H * U with hH'
  set A' := star U * A * U with hA'
  have hmulc : ∀ X Y : Matrix n n ℂ, star U * (X * Y) * U = (star U * X * U) * (star U * Y * U) := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), hU2, Matrix.one_mul]
  have hM' : star U * M * U = Complex.I • (H' * A' - A' * H') := by
    rw [hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hmulc, hmulc]
  have hA'psd : A'.PosSemidef := by
    have := hA.conjTranspose_mul_mul_same U
    rwa [← Matrix.star_eq_conjTranspose] at this
  have hωd : star U * ω * U = Matrix.diagonal (fun k => ((lam k : ℝ) : ℂ)) := by
    conv_lhs => rw [spec_diag ω hω.1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one]
  have hA'kk : ∀ k, (A' k k).re ≤ lam k := by
    intro k
    have hP : (star U * (ω - A) * U).PosSemidef := by
      have := hωA.conjTranspose_mul_mul_same U
      rwa [← Matrix.star_eq_conjTranspose] at this
    have h0 := (Complex.nonneg_iff.mp (hP.diag_nonneg (i := k))).1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hωd, Complex.sub_re] at h0
    simp at h0
    simpa [hA'] using h0
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => hω.eigenvalues_nonneg k
  have hlam1 : ∀ k, lam k ≤ 1 := fun k => eig_le_one_of_density ω hω hω1 k
  have hA'e : ∀ k l, ‖A' k l‖ ≤ Real.sqrt (lam k) ∧ ‖A' l k‖ ≤ Real.sqrt (lam k) := by
    intro k l
    have hkk := hA'kk k
    have hll := hA'kk l
    have hk0 : 0 ≤ (A' k k).re := (Complex.nonneg_iff.mp (hA'psd.diag_nonneg (i := k))).1
    have hl0 : 0 ≤ (A' l l).re := (Complex.nonneg_iff.mp (hA'psd.diag_nonneg (i := l))).1
    have hprod : (A' k k).re * (A' l l).re ≤ lam k := by
      have := hlam1 l
      nlinarith [hlam0 k]
    constructor
    · apply Real.le_sqrt_of_sq_le
      exact (psd_entry_sq_le A' hA'psd k l).trans hprod
    · apply Real.le_sqrt_of_sq_le
      have := psd_entry_sq_le A' hA'psd l k
      nlinarith
  have hH'e : ∀ k l, ‖H' k l‖ ≤ h := fun k l => conj_entry_le U H hU1 k l
  have hh0 : 0 ≤ h := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => norm_nonneg _))
  -- termwise estimate
  have hterm : ∀ k, ‖((((lam k + r) ^ 2)⁻¹ - c : ℝ) : ℂ) * (star U * M * U) k k‖ ≤
      (Fintype.card n : ℝ) * (2 * h) * (2 / (r * Real.sqrt r * (1 + r))) := by
    intro k
    rw [hM', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hcomm : ‖(H' * A' - A' * H') k k‖ ≤ (Fintype.card n : ℝ) * (2 * h * Real.sqrt (lam k)) := by
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hl : ∀ l, ‖H' k l * A' l k - A' k l * H' l k‖ ≤ 2 * h * Real.sqrt (lam k) := by
        intro l
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have e1 := (hA'e k l).2
        have e2 := (hA'e k l).1
        have f1 := hH'e k l
        have f2 := hH'e l k
        have g1 : ‖H' k l‖ * ‖A' l k‖ ≤ h * Real.sqrt (lam k) :=
          mul_le_mul f1 e1 (norm_nonneg _) hh0
        have g2 : ‖A' k l‖ * ‖H' l k‖ ≤ Real.sqrt (lam k) * h :=
          mul_le_mul e2 f2 (norm_nonneg _) (Real.sqrt_nonneg _)
        linarith
      calc ∑ l, ‖H' k l * A' l k - A' k l * H' l k‖ ≤ ∑ _l : n, 2 * h * Real.sqrt (lam k) :=
            Finset.sum_le_sum (fun l _ => hl l)
        _ = (Fintype.card n : ℝ) * (2 * h * Real.sqrt (lam k)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs := scalar_dom (lam k) r (hlam0 k) (hlam1 k) hr
    calc |((lam k + r) ^ 2)⁻¹ - c| * ‖(H' * A' - A' * H') k k‖
        ≤ |((lam k + r) ^ 2)⁻¹ - c| * ((Fintype.card n : ℝ) * (2 * h * Real.sqrt (lam k))) :=
          mul_le_mul_of_nonneg_left hcomm (abs_nonneg _)
      _ = (Fintype.card n : ℝ) * (2 * h) * (|((lam k + r) ^ 2)⁻¹ - c| * Real.sqrt (lam k)) := by ring
      _ ≤ (Fintype.card n : ℝ) * (2 * h) * (2 / (r * Real.sqrt r * (1 + r))) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
  rw [hQ]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun k _ => hterm k)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `X ↦ Re tr X` as an `ℝ`-linear map -/
noncomputable def trRe : Matrix n n ℂ →ₗ[ℝ] ℝ where
  toFun X := X.trace.re
  map_add' X Y := by simp [Matrix.trace_add]
  map_smul' c X := by simp [Matrix.trace_smul]

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_trace_re (f : ℝ → Matrix n n ℂ) (f' : Matrix n n ℂ) (t : ℝ)
    (h : HasDerivAt f f' t) : HasDerivAt (fun u => (f u).trace.re) f'.trace.re t := by
  have := (LinearMap.toContinuousLinearMap (trRe (n := n))).hasFDerivAt.comp_hasDerivAt t h
  exact this

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_inv (X : ℝ → Matrix n n ℂ) (X' : Matrix n n ℂ) (t : ℝ)
    (hX : HasDerivAt X X' t) (hU : IsUnit (X t)) :
    HasDerivAt (fun u => (X u)⁻¹) (-((X t)⁻¹ * X' * (X t)⁻¹)) t := by
  obtain ⟨u, hu⟩ := hU
  have hl : HasFDerivAt (𝕜 := ℝ) Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) (↑u⁻¹ : Matrix n n ℂ) ↑u⁻¹)) (X t) :=
    hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have h := hl.comp_hasDerivAt t hX
  have e : ∀ M : Matrix n n ℂ, M⁻¹ = Ring.inverse M := fun M => Matrix.nonsing_inv_eq_ringInverse M
  have hinv : (↑u⁻¹ : Matrix n n ℂ) = (X t)⁻¹ := by
    rw [e, ← hu, Ring.inverse_unit]
  have hfun : (fun v => (X v)⁻¹) = Ring.inverse ∘ X := by
    funext v
    simp only [Function.comp, e]
  rw [hfun]
  refine h.congr_deriv ?_
  rw [hinv]
  simp

lemma shift_isUnit (X : Matrix n n ℂ) (hX : X.PosSemidef) (r : ℝ) (hr : 0 < r) :
    IsUnit (X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by
  have h1 : (((r : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast hr)
  exact (Matrix.PosDef.posSemidef_add hX h1).isUnit

/-- the derivative of the entropy integrand -/
noncomputable def dFr (X M : Matrix n n ℂ) (r : ℝ) : ℝ :=
  r * (-((X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ * M *
    (X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹)).trace.re

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_Fr (ω : ℝ → Matrix n n ℂ) (M : Matrix n n ℂ) (t r : ℝ) (hr : 0 < r)
    (hω : HasDerivAt ω M t) (hpsd : (ω t).PosSemidef) (hM : M.trace = 0) :
    HasDerivAt (fun u => Fr (ω u) r) (dFr (ω t) M r) t := by
  have h1 := (hasDerivAt_trace_re ω M t hω).div_const (1 + r)
  have h2 := hasDerivAt_inv (fun u => ω u + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ)) M t
    (hω.add_const _) (shift_isUnit _ hpsd r hr)
  have h3 := (hasDerivAt_trace_re _ _ t h2).const_mul r
  have h4 := (h1.sub_const (Fintype.card n : ℝ)).add h3
  unfold Fr dFr
  refine h4.congr_deriv ?_
  rw [hM, Complex.zero_re, zero_div, zero_add]

/-- integrability of the dominating function `1/(√r (1+r))` -/
lemma integrable_dom : IntegrableOn (fun r : ℝ => 1 / (Real.sqrt r * (1 + r))) (Set.Ioi 0) := by
  set g : ℝ → ℝ := fun r => 2 * Real.arctan (Real.sqrt r) with hg
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (1 / (Real.sqrt x * (1 + x))) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hs := Real.hasDerivAt_sqrt hx0.ne'
    have ha := (Real.hasDerivAt_arctan (Real.sqrt x)).comp x hs
    have := ha.const_mul 2
    refine this.congr_deriv ?_
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    field_simp
    rw [hsq]
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    exact continuous_const.mul (Real.continuous_arctan.comp Real.continuous_sqrt)
  have hlim : Tendsto g atTop (𝓝 (2 * (Real.pi / 2))) := by
    have h1 : Tendsto (fun r => Real.arctan (Real.sqrt r)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_sqrt_atTop
    exact h1.const_mul 2
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun x hx => by
    have hx0 : (0 : ℝ) < x := hx
    have : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    positivity) hlim

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

lemma contOn_psi_sum (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    ContinuousOn (fun r => ∑ k, psi r (hX.1.eigenvalues k)) (Set.Ioi 0) := by
  refine continuousOn_finsetSum _ (fun k _ => ?_)
  have hk := hX.eigenvalues_nonneg k
  unfold psi
  refine ((continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_).sub
    continuousOn_const).add (continuousOn_id.div (continuousOn_const.add continuousOn_id) ?_)
  · intro r hr; have : (0 : ℝ) < r := hr; simp; linarith
  · intro r hr; have : (0 : ℝ) < r := hr; simp; linarith

lemma meas_Fr (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    AEStronglyMeasurable (fun r => Fr X r) (volume.restrict (Set.Ioi 0)) := by
  refine ((contOn_psi_sum X hX).aestronglyMeasurable measurableSet_Ioi).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (Fr_eq X hX r hr).symm

lemma integrable_Fr (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    Integrable (fun r => Fr X r) (volume.restrict (Set.Ioi 0)) := by
  have hi : Integrable (fun r => ∑ k, psi r (hX.1.eigenvalues k)) (volume.restrict (Set.Ioi 0)) :=
    integrable_finsetSum _ (fun k _ => integrable_psi _ (hX.eigenvalues_nonneg k))
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (Fr_eq X hX r hr).symm

lemma contOn_dFr (X M : Matrix n n ℂ) (hX : X.PosSemidef) :
    ContinuousOn (fun r => dFr X M r) (Set.Ioi 0) := by
  set U := (hX.1.eigenvectorUnitary : Matrix n n ℂ)
  set G : ℝ → Matrix n n ℂ := fun r =>
    U * Matrix.diagonal (fun k => (((hX.1.eigenvalues k + r)⁻¹ : ℝ) : ℂ)) * star U with hG
  have hGc : ContinuousOn G (Set.Ioi 0) := by
    have hd : ContinuousOn (fun r : ℝ => (fun k => (((hX.1.eigenvalues k + r)⁻¹ : ℝ) : ℂ)))
        (Set.Ioi 0) := by
      refine continuousOn_pi.mpr (fun k => ?_)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine (continuousOn_const.add continuousOn_id).inv₀ (fun r hr => ?_)
      have := hX.eigenvalues_nonneg k
      have : (0 : ℝ) < r := hr
      simp only [Pi.add_apply, id_eq]
      linarith
    have hdiag := (continuous_id.matrix_diagonal (n := n)).comp_continuousOn hd
    exact (continuousOn_const.mul hdiag).mul continuousOn_const
  have hrepr : ∀ r ∈ Set.Ioi (0 : ℝ), dFr X M r = r * (-(G r * M * G r)).trace.re := by
    intro r hr
    unfold dFr
    rw [inv_shift_diag X hX r hr]
  refine ContinuousOn.congr ?_ hrepr
  refine continuousOn_id.mul ?_
  have h1 : ContinuousOn (fun r => -(G r * M * G r)) (Set.Ioi 0) :=
    ((hGc.mul continuousOn_const).mul hGc).neg
  exact Complex.continuous_re.comp_continuousOn
    ((continuous_id.matrix_trace).comp_continuousOn h1)

lemma dFr_bound (ω A H : Matrix n n ℂ) (hω : ω.PosSemidef) (hω1 : ω.trace = 1)
    (hA : A.PosSemidef) (hωA : (ω - A).PosSemidef) (r : ℝ) (hr : 0 < r) :
    ‖dFr ω (Complex.I • (H * A - A * H)) r‖ ≤
      4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖) * (1 / (Real.sqrt r * (1 + r))) := by
  have hb := dom_bound ω A H hω hω1 hA hωA r hr
  unfold dFr
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
  have h1 : |(-((ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ * (Complex.I • (H * A - A * H)) *
      (ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹)).trace.re| ≤
      ‖((ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ * (Complex.I • (H * A - A * H)) *
        (ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹).trace‖ := by
    rw [Matrix.trace_neg, Complex.neg_re, abs_neg]
    exact Complex.abs_re_le_norm _
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  calc r * |(-((ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ * (Complex.I • (H * A - A * H)) *
        (ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹)).trace.re|
      ≤ r * (4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖) / (r * Real.sqrt r * (1 + r))) :=
        mul_le_mul_of_nonneg_left (h1.trans hb) hr.le
    _ = 4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖) * (1 / (Real.sqrt r * (1 + r))) := by
        field_simp

open scoped Matrix.Norms.L2Operator in
/-- **Differentiability of the entropy** along a curve `ω_t` of density matrices with
`ω_t' = i[H, A_t]`, `0 ≤ A_t ≤ ω_t`. -/
lemma entropy_hasDerivAt (ω A : ℝ → Matrix n n ℂ) (H : Matrix n n ℂ)
    (hω : ∀ t, (ω t).PosSemidef) (hω1 : ∀ t, (ω t).trace = 1)
    (hA : ∀ t, (A t).PosSemidef) (hωA : ∀ t, (ω t - A t).PosSemidef)
    (hd : ∀ t, HasDerivAt ω (Complex.I • (H * A t - A t * H)) t) :
    HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (ω t))
      (-∫ r in Set.Ioi 0, dFr (ω 0) (Complex.I • (H * A 0 - A 0 * H)) r) 0 := by
  set C : ℝ := 4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖) with hC
  have hM0 : ∀ t, (Complex.I • (H * A t - A t * H)).trace = 0 := by
    intro t
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H (A t), sub_self, smul_zero]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi 0))
    (F := fun t r => Fr (ω t) r) (F' := fun t r => dFr (ω t) (Complex.I • (H * A t - A t * H)) r)
    (x₀ := 0) (bound := fun r => C * (1 / (Real.sqrt r * (1 + r)))) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall (fun t => meas_Fr (ω t) (hω t)))
    (integrable_Fr (ω 0) (hω 0))
    ((contOn_dFr (ω 0) _ (hω 0)).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      intro t _
      exact dFr_bound (ω t) (A t) H (hω t) (hω1 t) (hA t) (hωA t) r hr)
    (integrable_dom.const_mul C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      intro t _
      exact hasDerivAt_Fr ω _ t r hr (hd t) (hω t) (hM0 t))
  have hfun : (fun t => FuchsThesis.Holevo.vnEntropy (ω t)) =
      fun t => -∫ r in Set.Ioi 0, Fr (ω t) r := funext (fun t => vnEntropy_eq _ (hω t))
  rw [hfun]
  exact key.2.neg

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

/-- `∫₀^∞ r((a+r)⁻² − (b+r)⁻²) dr = log b − log a` -/
lemma integral_g (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => r * (((a + r) ^ 2)⁻¹ - ((b + r) ^ 2)⁻¹)) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi 0, r * (((a + r) ^ 2)⁻¹ - ((b + r) ^ 2)⁻¹) = Real.log b - Real.log a := by
  set G : ℝ → ℝ := fun r => Real.log (a + r) + a / (a + r) - Real.log (b + r) - b / (b + r) with hG
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt G (r * (((a + r) ^ 2)⁻¹ - ((b + r) ^ 2)⁻¹)) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have h1 : a + r ≠ 0 := by linarith
    have h2 : b + r ≠ 0 := by linarith
    have d1 := ((hasDerivAt_id r).const_add a).log h1
    have d2 := (hasDerivAt_const r a).div ((hasDerivAt_id r).const_add a) h1
    have d3 := ((hasDerivAt_id r).const_add b).log h2
    have d4 := (hasDerivAt_const r b).div ((hasDerivAt_id r).const_add b) h2
    have := ((d1.add d2).sub d3).sub d4
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hcont : ContinuousWithinAt G (Set.Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    have c1 : ContinuousAt (fun r : ℝ => a + r) 0 := continuousAt_const.add continuousAt_id
    have c2 : ContinuousAt (fun r : ℝ => b + r) 0 := continuousAt_const.add continuousAt_id
    have n1 : a + 0 ≠ 0 := by linarith
    have n2 : b + 0 ≠ 0 := by linarith
    exact (((c1.log n1).add (continuousAt_const.div c1 n1)).sub (c2.log n2)).sub
      (continuousAt_const.div c2 n2)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have t1 : Tendsto (fun r : ℝ => a / (a + r)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    have t2 : Tendsto (fun r : ℝ => b / (b + r)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    have hq : Tendsto (fun r : ℝ => 1 + (a - b) / (b + r)) atTop (𝓝 1) := by
      have : Tendsto (fun r : ℝ => (a - b) / (b + r)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
      simpa using this.const_add 1
    have t3 : Tendsto (fun r : ℝ => Real.log (1 + (a - b) / (b + r))) atTop (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
      rw [Real.log_one] at this
      exact this
    have hsum := (t3.add t1).sub t2
    simp only [add_zero, sub_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    simp only [hG]
    have h1 : (0 : ℝ) < a + r := by linarith
    have h2 : (0 : ℝ) < b + r := by linarith
    have : Real.log (1 + (a - b) / (b + r)) = Real.log (a + r) - Real.log (b + r) := by
      rw [← Real.log_div h1.ne' h2.ne']
      congr 1
      field_simp
      ring
    rw [this]
    ring
  have hint : IntegrableOn (fun r : ℝ => r * (((a + r) ^ 2)⁻¹ - ((b + r) ^ 2)⁻¹)) (Set.Ioi 0) := by
    rcases le_total a b with hab | hab
    · refine integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun r hr => ?_) hlim
      have hr0 : (0 : ℝ) < r := hr
      apply mul_nonneg hr0.le
      rw [sub_nonneg]
      apply inv_anti₀ (by positivity)
      nlinarith
    · refine integrableOn_Ioi_deriv_of_nonpos hcont hderiv (fun r hr => ?_) hlim
      have hr0 : (0 : ℝ) < r := hr
      apply mul_nonpos_of_nonneg_of_nonpos hr0.le
      rw [sub_nonpos]
      apply inv_anti₀ (by positivity)
      nlinarith
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  simp only [hG, add_zero]
  rw [div_self ha.ne', div_self hb.ne']
  ring

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Identification of the entropy derivative**: `Λ = Re(−i tr(H [A, log ω]))`. -/
lemma Lambda_eq (ω A H : Matrix n n ℂ) (hω : ω.PosSemidef) (hA : A.PosSemidef)
    (hωA : (ω - A).PosSemidef) :
    -∫ r in Set.Ioi 0, dFr ω (Complex.I • (H * A - A * H)) r =
      (-(Complex.I * (H * (A * cfc Real.log ω - cfc Real.log ω * A)).trace)).re := by
  set U := (hω.1.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set lam := hω.1.eigenvalues with hlam
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem (hω.1.eigenvectorUnitary).prop
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem (hω.1.eigenvectorUnitary).prop
  set H' := star U * H * U with hH'
  set A' := star U * A * U with hA'
  set M := Complex.I • (H * A - A * H) with hM
  have hmulc : ∀ X Y : Matrix n n ℂ, star U * (X * Y) * U = (star U * X * U) * (star U * Y * U) := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), hU2, Matrix.one_mul]
  have hA'psd : A'.PosSemidef := by
    have := hA.conjTranspose_mul_mul_same U
    rwa [← Matrix.star_eq_conjTranspose] at this
  have hωd : star U * ω * U = Matrix.diagonal (fun k => ((lam k : ℝ) : ℂ)) := by
    conv_lhs => rw [spec_diag ω hω.1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one]
  have hA'kk : ∀ k, (A' k k).re ≤ lam k := by
    intro k
    have hP : (star U * (ω - A) * U).PosSemidef := by
      have := hωA.conjTranspose_mul_mul_same U
      rwa [← Matrix.star_eq_conjTranspose] at this
    have h0 := (Complex.nonneg_iff.mp (hP.diag_nonneg (i := k))).1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hωd, Complex.sub_re] at h0
    simp at h0
    simpa [hA'] using h0
  have hA'0 : ∀ k, 0 ≤ (A' k k).re := fun k =>
    (Complex.nonneg_iff.mp (hA'psd.diag_nonneg (i := k))).1
  have hpos : ∀ k l, A' l k ≠ 0 → 0 < lam k ∧ 0 < lam l := by
    intro k l hne
    have hsq := psd_entry_sq_le A' hA'psd l k
    have hn : 0 < ‖A' l k‖ ^ 2 := by positivity
    have hk0 : 0 ≤ lam k := hω.eigenvalues_nonneg k
    have hl0 : 0 ≤ lam l := hω.eigenvalues_nonneg l
    constructor
    · rcases hk0.lt_or_eq with h | h
      · exact h
      · exfalso
        have : (A' k k).re ≤ 0 := by have := hA'kk k; rw [← h] at this; exact this
        have : (A' l l).re * (A' k k).re ≤ 0 := by
          apply mul_nonpos_of_nonneg_of_nonpos (hA'0 l) this
        linarith
    · rcases hl0.lt_or_eq with h | h
      · exact h
      · exfalso
        have : (A' l l).re ≤ 0 := by have := hA'kk l; rw [← h] at this; exact this
        have : (A' l l).re * (A' k k).re ≤ 0 := by
          apply mul_nonpos_of_nonpos_of_nonneg this (hA'0 k)
        linarith
  set c : n → n → ℂ := fun k l => Complex.I * H' k l * A' l k with hc
  set g : n → n → ℝ → ℝ := fun k l r => r * (((lam k + r) ^ 2)⁻¹ - ((lam l + r) ^ 2)⁻¹) with hg
  -- representation of the integrand
  have hrepr : ∀ r ∈ Set.Ioi (0 : ℝ), -dFr ω M r = (∑ k, ∑ l, c k l * ((g k l r : ℝ) : ℂ)).re := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    set R := (ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ with hR
    have hRd : R = U * Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) * star U :=
      inv_shift_diag ω hω r hr0
    have h1 : (R * M * R).trace = (R * R * M).trace := by
      rw [Matrix.trace_mul_comm (R * M) R, Matrix.mul_assoc]
    have h2 : R * R = U * Matrix.diagonal (fun k => ((((lam k + r) ^ 2)⁻¹ : ℝ) : ℂ)) * star U := by
      rw [hRd]
      have : U * Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) * star U *
          (U * Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) * star U) =
          U * (Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) *
            Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ))) * star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
      rw [this, Matrix.diagonal_mul_diagonal]
      congr 3
      funext k
      rw [← Complex.ofReal_mul, pow_two, mul_inv]
    have hM' : star U * M * U = Complex.I • (H' * A' - A' * H') := by
      rw [hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hmulc, hmulc]
    have htr : (R * M * R).trace = ∑ k, ∑ l, ((((lam k + r) ^ 2)⁻¹ : ℝ) : ℂ) *
        (Complex.I * (H' k l * A' l k - A' k l * H' l k)) := by
      rw [h1, h2, trace_conjD_mul, hM']
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    unfold dFr
    rw [← hR, Matrix.trace_neg, Complex.neg_re, mul_neg, neg_neg, htr]
    -- rearrange the double sum
    have hsplit : ∑ k, ∑ l, ((((lam k + r) ^ 2)⁻¹ : ℝ) : ℂ) *
        (Complex.I * (H' k l * A' l k - A' k l * H' l k)) =
        ∑ k, ∑ l, ((((lam k + r) ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.I * (H' k l * A' l k)) -
        ∑ k, ∑ l, ((((lam l + r) ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.I * (H' k l * A' l k)) := by
      rw [Finset.sum_comm (f := fun k l => ((((lam l + r) ^ 2)⁻¹ : ℝ) : ℂ) *
        (Complex.I * (H' k l * A' l k))), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring
    rw [hsplit, ← Finset.sum_sub_distrib, Complex.re_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_sub_distrib, Complex.re_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [hc, hg]
    rw [← Complex.re_ofReal_mul]
    congr 1
    push_cast
    ring
  -- termwise integrals
  have hkl : ∀ k l, Integrable (fun r => c k l * ((g k l r : ℝ) : ℂ)) (volume.restrict (Set.Ioi 0)) ∧
      ∫ r in Set.Ioi 0, c k l * ((g k l r : ℝ) : ℂ) =
        c k l * ((Real.log (lam l) - Real.log (lam k) : ℝ) : ℂ) := by
    intro k l
    by_cases h0 : A' l k = 0
    · have hc0 : c k l = 0 := by simp [hc, h0]
      simp [hc0]
    · obtain ⟨hk, hl⟩ := hpos k l h0
      obtain ⟨hi, hv⟩ := integral_g (lam k) (lam l) hk hl
      refine ⟨(hi.ofReal).const_mul (c k l), ?_⟩
      rw [integral_const_mul, integral_complex_ofReal]
      simp only [hg]
      rw [hv]
  have hint : Integrable (fun r => ∑ k, ∑ l, c k l * ((g k l r : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) :=
    integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => (hkl k l).1))
  rw [← integral_neg, setIntegral_congr_fun measurableSet_Ioi hrepr]
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [hre, integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => (hkl k l).1))]
  simp_rw [integral_finsetSum _ (fun l _ => (hkl _ l).1)]
  simp_rw [fun k l => (hkl k l).2]
  -- the right-hand side in the eigenbasis
  have hLd : cfc Real.log ω = U * Matrix.diagonal (fun k => ((Real.log (lam k) : ℝ) : ℂ)) * star U :=
    cfc_diag ω hω.1 Real.log
  have hLc : star U * cfc Real.log ω * U = Matrix.diagonal (fun k => ((Real.log (lam k) : ℝ) : ℂ)) := by
    rw [hLd]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one]
  set D := Matrix.diagonal (fun k => ((Real.log (lam k) : ℝ) : ℂ)) with hD
  have hconj : ∀ X : Matrix n n ℂ, (H * X).trace = (H' * (star U * X * U)).trace := by
    intro X
    rw [hH', ← hmulc, Matrix.trace_mul_comm (star U * (H * X)) U, ← Matrix.mul_assoc, hU2,
      Matrix.one_mul]
  have hX : star U * (A * cfc Real.log ω - cfc Real.log ω * A) * U = A' * D - D * A' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hmulc, hmulc, hLc]
  have htrsum : (H' * (A' * D - D * A')).trace = ∑ k, ∑ l, H' k l *
      (A' l k * ((Real.log (lam k) : ℝ) : ℂ) - ((Real.log (lam l) : ℝ) : ℂ) * A' l k) := by
    unfold Matrix.trace Matrix.diag
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Matrix.sub_apply, hD, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hconj, hX, htrsum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [hc]
  push_cast
  ring

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

lemma expI_mul_expnegI (H : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) = 1 := by
  rw [neg_smul, ← Matrix.exp_add_of_commute _ _
    (Commute.neg_right (Commute.refl ((Complex.I * (t : ℂ)) • H))), add_neg_cancel,
    NormedSpace.exp_zero]

lemma expnegI_mul_expI (H : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) * NormedSpace.exp ((Complex.I * (t : ℂ)) • H) = 1 := by
  rw [neg_smul, ← Matrix.exp_add_of_commute _ _
    (Commute.neg_left (Commute.refl ((Complex.I * (t : ℂ)) • H))), neg_add_cancel,
    NormedSpace.exp_zero]

lemma star_expI (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) =
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
  rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 2
  simp [Complex.conj_ofReal]

lemma evolve_eq (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) (X : Matrix n n ℂ) :
    SharpQMix.evolve H t X = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * X *
      star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) := by
  unfold SharpQMix.evolve
  rw [star_expI H hH t]

lemma evolve_psd (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) (X : Matrix n n ℂ)
    (hX : X.PosSemidef) : (SharpQMix.evolve H t X).PosSemidef := by
  rw [evolve_eq H hH t X]
  have := hX.conjTranspose_mul_mul_same (star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)))
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at this

lemma evolve_trace (H : Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    (SharpQMix.evolve H t X).trace = X.trace := by
  unfold SharpQMix.evolve
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, expnegI_mul_expI, Matrix.one_mul]

lemma evolve_zero (H : Matrix n n ℂ) (X : Matrix n n ℂ) : SharpQMix.evolve H 0 X = X := by
  unfold SharpQMix.evolve
  simp

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_expI (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((Complex.I * (u : ℂ)) • H))
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * (Complex.I • H)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) t
  have e : ∀ u : ℝ, (Complex.I * (u : ℂ)) • H = u • (Complex.I • H) := by
    intro u
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  simp only [e]
  exact h

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_expnegI (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((-(Complex.I * (u : ℂ))) • H))
      (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) * (-(Complex.I • H))) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(Complex.I • H)) t
  have e : ∀ u : ℝ, (-(Complex.I * (u : ℂ))) • H = u • (-(Complex.I • H)) := by
    intro u
    rw [smul_neg, ← Complex.coe_smul, smul_smul, mul_comm, neg_smul]
  simp only [e]
  exact h

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_evolve (H : Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    HasDerivAt (fun u => SharpQMix.evolve H u X)
      (Complex.I • (H * SharpQMix.evolve H t X - SharpQMix.evolve H t X * H)) t := by
  unfold SharpQMix.evolve
  have h1 := hasDerivAt_expI H t
  have h2 := hasDerivAt_expnegI H t
  have h := (h1.mul_const X).mul h2
  refine h.congr_deriv ?_
  set E := NormedSpace.exp ((Complex.I * (t : ℂ)) • H)
  set E' := NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)
  have hc : E * (Complex.I • H) = (Complex.I • H) * E := by
    have : Commute ((Complex.I * (t : ℂ)) • H) (Complex.I • H) :=
      ((Commute.refl H).smul_left _).smul_right _
    exact (this.exp_left).eq
  rw [hc]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, smul_sub, Matrix.mul_assoc]
  abel

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

lemma smul_psd_real (X : Matrix n n ℂ) (hX : X.PosSemidef) (c : ℝ) (hc : 0 ≤ c) :
    (((c : ℝ) : ℂ) • X).PosSemidef := hX.smul (by exact_mod_cast hc)

open scoped Matrix.Norms.L2Operator in
/-- the entropy derivative along the binary mixture -/
lemma deriv_binaryMix (ρ₁ ρ₂ H : Matrix n n ℂ) (p : ℝ) (hρ₁ : SharpQMix.IsDensity ρ₁)
    (hρ₂ : SharpQMix.IsDensity ρ₂) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hH : H.IsHermitian) :
    HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (SharpQMix.binaryMix p ρ₁ ρ₂ H t))
      ((-(Complex.I * (H * (((p : ℂ) • ρ₂) * cfc Real.log (((1 - p : ℝ) : ℂ) • ρ₁ + (p : ℂ) • ρ₂) -
        cfc Real.log (((1 - p : ℝ) : ℂ) • ρ₁ + (p : ℂ) • ρ₂) * ((p : ℂ) • ρ₂))).trace)).re) 0 := by
  have hp0 : 0 ≤ p := hp.1
  have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
  set A : ℝ → Matrix n n ℂ := fun t => (p : ℂ) • SharpQMix.evolve H t ρ₂ with hAdef
  have hZ : ∀ t, (SharpQMix.evolve H t ρ₂).PosSemidef := fun t => evolve_psd H hH t ρ₂ hρ₂.1
  have hA : ∀ t, (A t).PosSemidef := fun t => smul_psd_real _ (hZ t) p hp0
  have hω : ∀ t, (SharpQMix.binaryMix p ρ₁ ρ₂ H t).PosSemidef := fun t =>
    (smul_psd_real ρ₁ hρ₁.1 _ hp1).add (hA t)
  have hω1 : ∀ t, (SharpQMix.binaryMix p ρ₁ ρ₂ H t).trace = 1 := by
    intro t
    unfold SharpQMix.binaryMix
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, evolve_trace, hρ₁.2, hρ₂.2]
    simp
  have hωA : ∀ t, (SharpQMix.binaryMix p ρ₁ ρ₂ H t - A t).PosSemidef := by
    intro t
    unfold SharpQMix.binaryMix
    rw [hAdef, add_sub_cancel_right]
    exact smul_psd_real ρ₁ hρ₁.1 _ hp1
  have hd : ∀ t, HasDerivAt (fun t => SharpQMix.binaryMix p ρ₁ ρ₂ H t)
      (Complex.I • (H * A t - A t * H)) t := by
    intro t
    have h := ((hasDerivAt_evolve H t ρ₂).const_smul (p : ℂ)).const_add (((1 - p : ℝ) : ℂ) • ρ₁)
    unfold SharpQMix.binaryMix
    refine h.congr_deriv ?_
    simp only [hAdef, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    rw [smul_comm]
  have key := entropy_hasDerivAt (fun t => SharpQMix.binaryMix p ρ₁ ρ₂ H t) A H hω hω1 hA hωA hd
  rw [Lambda_eq _ _ H (hω 0) (hA 0) (hωA 0)] at key
  have h0 : SharpQMix.binaryMix p ρ₁ ρ₂ H 0 = ((1 - p : ℝ) : ℂ) • ρ₁ + (p : ℂ) • ρ₂ := by
    unfold SharpQMix.binaryMix
    rw [evolve_zero]
  have hA0 : A 0 = (p : ℂ) • ρ₂ := by
    simp only [hAdef, evolve_zero]
  rw [h0, hA0] at key
  exact key

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
lemma sq_le_norm_sq (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    (((‖H‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - H * H).PosSemidef := by
  have hsa : IsSelfAdjoint (H * H) := by
    have hs : star H = H := hH
    show star (H * H) = H * H
    rw [star_mul, hs]
  have h1 := hsa.le_algebraMap_norm_self
  have h2 : ‖H * H‖ = ‖H‖ ^ 2 := by
    have := CStarRing.norm_star_mul_self (x := H)
    rw [Matrix.star_eq_conjTranspose, hH.eq] at this
    rw [this, pow_two]
  rw [h2, Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at h1
  rw [Complex.coe_smul]
  exact h1

open scoped Matrix.Norms.L2Operator in
/-- `|tr(H X)| ≤ ‖H‖ ‖X‖₁` -/
lemma trace_mul_le (X H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ‖(H * X).trace‖ ≤ SharpQMix.opNorm H * WildeQIT.traceNorm X := by
  have hon : SharpQMix.opNorm H = ‖H‖ := rfl
  rw [hon, Matrix.trace_mul_comm]
  by_cases h0 : ‖H‖ = 0
  · have : H = 0 := norm_eq_zero.mp h0
    subst this
    simp
  have hc : 0 < ‖H‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  set A' : Matrix n n ℂ := (((‖H‖)⁻¹ : ℝ) : ℂ) • H with hA'
  have hA'le : A'ᴴ * A' ≤ 1 := by
    rw [Matrix.le_iff]
    have hAh : A'ᴴ = A' := by
      rw [hA', Matrix.conjTranspose_smul, hH.eq]
      simp [Complex.conj_ofReal]
    rw [hAh, hA', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have e : (1 : Matrix n n ℂ) - ((((‖H‖)⁻¹ : ℝ) : ℂ) * (((‖H‖)⁻¹ : ℝ) : ℂ)) • (H * H) =
        ((((‖H‖)⁻¹ ^ 2 : ℝ)) : ℂ) • (((‖H‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - H * H) := by
      rw [smul_sub, smul_smul]
      congr 1
      · rw [← Complex.ofReal_mul]
        have : ‖H‖⁻¹ ^ 2 * ‖H‖ ^ 2 = 1 := by field_simp
        rw [this, Complex.ofReal_one, one_smul]
      · congr 1
        push_cast
        ring
    rw [e]
    exact (sq_le_norm_sq H hH).smul (by positivity)
  have hd := (BenyOreshkov.AQEC.traceNorm_dual X).2 A' hA'le
  rw [hA', Matrix.mul_smul, Matrix.trace_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_pos hc] at hd
  rw [inv_mul_le_iff₀ hc] at hd
  exact hd

/-- **Theorem 2 (i), the bound**. -/
lemma part1 (ρ₁ ρ₂ H : Matrix n n ℂ) (p : ℝ) (hρ₁ : SharpQMix.IsDensity ρ₁)
    (hρ₂ : SharpQMix.IsDensity ρ₂) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hH : H.IsHermitian) :
    ∃ Λ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (SharpQMix.binaryMix p ρ₁ ρ₂ H t)) Λ 0 ∧
      |Λ| ≤ SharpQMix.opNorm H * Real.binEntropy p := by
  refine ⟨_, deriv_binaryMix ρ₁ ρ₂ H p hρ₁ hρ₂ hp hH, ?_⟩
  set B := ((1 - p : ℝ) : ℂ) • ρ₁ + (p : ℂ) • ρ₂ with hB
  set A := (p : ℂ) • ρ₂ with hA
  have hp0 : 0 ≤ p := hp.1
  have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
  have hApsd : A.PosSemidef := smul_psd_real _ hρ₂.1 p hp0
  have hBA : (B - A).PosSemidef := by
    rw [hB, hA, add_sub_cancel_right]
    exact smul_psd_real _ hρ₁.1 _ hp1
  have hB1 : B.trace = 1 := by
    rw [hB, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ₁.2, hρ₂.2]
    simp
  have hAtr : A.trace.re = p := by
    rw [hA, Matrix.trace_smul, hρ₂.2]
    simp
  have h16 := (SharpQMix.eq_16 A B hApsd hBA hB1 p hAtr).1
  have hX : A * cfc Real.log B - cfc Real.log B * A = SharpQMix.comm A (SharpQMix.matLog B) := rfl
  rw [hX]
  calc |(-(Complex.I * (H * SharpQMix.comm A (SharpQMix.matLog B)).trace)).re|
      ≤ ‖-(Complex.I * (H * SharpQMix.comm A (SharpQMix.matLog B)).trace)‖ := Complex.abs_re_le_norm _
    _ = ‖(H * SharpQMix.comm A (SharpQMix.matLog B)).trace‖ := by
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
    _ ≤ SharpQMix.opNorm H * WildeQIT.traceNorm (SharpQMix.comm A (SharpQMix.matLog B)) :=
        trace_mul_le _ H hH
    _ ≤ SharpQMix.opNorm H * Real.binEntropy p := by
        apply mul_le_mul_of_nonneg_left h16
        exact norm_nonneg _

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

/-- trace norm of a zero-diagonal anti-Hermitian `2 × 2` matrix -/
lemma traceNorm_two (X : Matrix (Fin 2) (Fin 2) ℂ) (h00 : X 0 0 = 0) (h11 : X 1 1 = 0)
    (h10 : X 1 0 = -star (X 0 1)) : WildeQIT.traceNorm X = 2 * ‖X 0 1‖ := by
  set z := X 0 1 with hz
  have hXX : Xᴴ * X = algebraMap NNReal (Matrix (Fin 2) (Fin 2) ℂ) (‖z‖₊ ^ 2) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11, h10, ← hz, Matrix.one_apply,
        NNReal.smul_def, Complex.mul_conj', Complex.conj_conj, Complex.conj_mul']
  unfold WildeQIT.traceNorm
  rw [hXX, CFC.sqrt_algebraMap, NNReal.sqrt_sq, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul,
    Matrix.trace_one]
  simp [NNReal.smul_def]
  ring

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

/-- the phase `i z / |z|` -/
noncomputable def wph (z : ℂ) : ℂ := Complex.I * z * ((‖z‖ : ℂ))⁻¹

lemma wph_mul_star (z : ℂ) (hz : z ≠ 0) : wph z * star (wph z) = 1 := by
  unfold wph
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, norm_mul,
    Complex.norm_I, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp
  simp

/-- the optimal Hamiltonian for a zero-diagonal anti-Hermitian `2 × 2` matrix -/
noncomputable def Hopt (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, wph z; star (wph z), 0]

lemma Hopt_herm (z : ℂ) : (Hopt z).IsHermitian := by
  unfold Hopt
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

lemma Hopt_sq (z : ℂ) (hz : z ≠ 0) : Hopt z * Hopt z = 1 := by
  have key := wph_mul_star z hz
  have key2 : star (wph z) * wph z = 1 := by rw [mul_comm]; exact key
  rw [Complex.star_def] at key key2
  unfold Hopt
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, key, key2]

open scoped Matrix.Norms.L2Operator in
lemma Hopt_opNorm (z : ℂ) (hz : z ≠ 0) : SharpQMix.opNorm (Hopt z) = 1 := by
  have h : SharpQMix.opNorm (Hopt z) = ‖Hopt z‖ := rfl
  rw [h]
  have h1 := CStarRing.norm_star_mul_self (x := Hopt z)
  rw [Matrix.star_eq_conjTranspose, (Hopt_herm z).eq, Hopt_sq z hz, CStarRing.norm_one] at h1
  have h0 := norm_nonneg (Hopt z)
  nlinarith

lemma trace_Hopt (X : Matrix (Fin 2) (Fin 2) ℂ) (h00 : X 0 0 = 0) (h11 : X 1 1 = 0)
    (h10 : X 1 0 = -star (X 0 1)) (hz : X 0 1 ≠ 0) :
    (-(Complex.I * (Hopt (X 0 1) * X).trace)).re = -(2 * ‖X 0 1‖) := by
  set z := X 0 1 with hzdef
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have htr : (Hopt z * X).trace = wph z * (-star z) + star (wph z) * z := by
    unfold Hopt
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    simp [h00, h11, h10, ← hzdef]
  rw [htr]
  unfold wph
  have e1 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e : Complex.I * z * ((‖z‖ : ℂ))⁻¹ * -star z + star (Complex.I * z * ((‖z‖ : ℂ))⁻¹) * z =
      -(2 * Complex.I * (‖z‖ : ℂ)) := by
    have hconj : star (Complex.I * z * ((‖z‖ : ℂ))⁻¹) = -Complex.I * star z * ((‖z‖ : ℂ))⁻¹ := by
      rw [star_mul', star_mul', star_inv₀]
      simp [Complex.star_def, Complex.conj_ofReal]
    rw [hconj]
    calc Complex.I * z * ((‖z‖ : ℂ))⁻¹ * -star z + -Complex.I * star z * ((‖z‖ : ℂ))⁻¹ * z
        = -(2 * Complex.I) * (z * star z) * ((‖z‖ : ℂ))⁻¹ := by ring
      _ = -(2 * Complex.I * (‖z‖ : ℂ)) := by
          rw [e1]
          have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hnz
          field_simp
          push_cast
          ring
  rw [e]
  simp

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- **Differentiability of the entropy**, general form: a curve of density matrices with traceless
derivative `M t`, whose integrand derivative is uniformly dominated. -/
lemma entropy_hasDerivAt_gen (ω M : ℝ → Matrix n n ℂ) (C : ℝ)
    (hω : ∀ t, (ω t).PosSemidef) (hd : ∀ t, HasDerivAt ω (M t) t) (hM0 : ∀ t, (M t).trace = 0)
    (hbound : ∀ t r, 0 < r → ‖dFr (ω t) (M t) r‖ ≤ C * (1 / (Real.sqrt r * (1 + r)))) :
    HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (ω t))
      (-∫ r in Set.Ioi 0, dFr (ω 0) (M 0) r) 0 := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi 0))
    (F := fun t r => Fr (ω t) r) (F' := fun t r => dFr (ω t) (M t) r)
    (x₀ := 0) (bound := fun r => C * (1 / (Real.sqrt r * (1 + r)))) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall (fun t => meas_Fr (ω t) (hω t)))
    (integrable_Fr (ω 0) (hω 0))
    ((contOn_dFr (ω 0) _ (hω 0)).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      intro t _
      exact hbound t r hr)
    (integrable_dom.const_mul C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      intro t _
      exact hasDerivAt_Fr ω _ t r hr (hd t) (hω t) (hM0 t))
  have hfun : (fun t => FuchsThesis.Holevo.vnEntropy (ω t)) =
      fun t => -∫ r in Set.Ioi 0, Fr (ω t) r := funext (fun t => vnEntropy_eq _ (hω t))
  rw [hfun]
  exact key.2.neg

lemma dFr_sum {k : ℕ} (X : Matrix n n ℂ) (M : Fin k → Matrix n n ℂ) (r : ℝ) :
    dFr X (∑ i, M i) r = ∑ i, dFr X (M i) r := by
  unfold dFr
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib, Matrix.trace_sum, Complex.re_sum,
    Finset.mul_sum]

/-- integrability of the derivative integrand -/
lemma integrable_dFr (ω A H : Matrix n n ℂ) (hω : ω.PosSemidef) (hω1 : ω.trace = 1)
    (hA : A.PosSemidef) (hωA : (ω - A).PosSemidef) :
    Integrable (fun r => dFr ω (Complex.I • (H * A - A * H)) r) (volume.restrict (Set.Ioi 0)) := by
  refine (integrable_dom.const_mul (4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖))).mono'
    ((contOn_dFr ω _ hω).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact dFr_bound ω A H hω hω1 hA hωA r hr

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

lemma sum_erase_psd {k : ℕ} (A : Fin k → Matrix n n ℂ) (hA : ∀ i, (A i).PosSemidef) (i : Fin k) :
    (∑ j, A j - A i).PosSemidef := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ (fun j _ => hA j)

open scoped Matrix.Norms.L2Operator in
/-- the entropy derivative along the ensemble mixture -/
lemma deriv_ensemble {k : ℕ} (p : Fin k → ℝ) (ρ Hm : Fin k → Matrix n n ℂ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hρ : ∀ i, SharpQMix.IsDensity (ρ i)) (hH : ∀ i, (Hm i).IsHermitian) :
    HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (SharpQMix.ensembleMix p ρ Hm t))
      (∑ i, (-(Complex.I * (Hm i * (((p i : ℂ) • ρ i) * cfc Real.log (∑ j, (p j : ℂ) • ρ j) -
        cfc Real.log (∑ j, (p j : ℂ) • ρ j) * ((p i : ℂ) • ρ i))).trace)).re) 0 := by
  set A : Fin k → ℝ → Matrix n n ℂ := fun i t => (p i : ℂ) • SharpQMix.evolve (Hm i) t (ρ i)
    with hAdef
  have hA : ∀ i t, (A i t).PosSemidef := fun i t =>
    smul_psd_real _ (evolve_psd (Hm i) (hH i) t (ρ i) (hρ i).1) (p i) (hp0 i)
  have hωeq : ∀ t, SharpQMix.ensembleMix p ρ Hm t = ∑ i, A i t := fun t => rfl
  have hω : ∀ t, (SharpQMix.ensembleMix p ρ Hm t).PosSemidef := fun t => by
    rw [hωeq]; exact Matrix.posSemidef_sum _ (fun i _ => hA i t)
  have hω1 : ∀ t, (SharpQMix.ensembleMix p ρ Hm t).trace = 1 := by
    intro t
    rw [hωeq, Matrix.trace_sum]
    simp only [hAdef, Matrix.trace_smul, evolve_trace, (hρ _).2, smul_eq_mul, mul_one]
    exact_mod_cast hp1
  have hωA : ∀ i t, (SharpQMix.ensembleMix p ρ Hm t - A i t).PosSemidef := fun i t => by
    rw [hωeq]; exact sum_erase_psd (fun j => A j t) (fun j => hA j t) i
  set M : ℝ → Matrix n n ℂ := fun t => ∑ i, Complex.I • (Hm i * A i t - A i t * Hm i) with hMdef
  have hd : ∀ t, HasDerivAt (fun t => SharpQMix.ensembleMix p ρ Hm t) (M t) t := by
    intro t
    have h : HasDerivAt (fun u => ∑ i, A i u) (∑ i, Complex.I • (Hm i * A i t - A i t * Hm i)) t := by
      apply HasDerivAt.fun_sum
      intro i _
      have hi := (hasDerivAt_evolve (Hm i) t (ρ i)).const_smul (p i : ℂ)
      refine hi.congr_deriv ?_
      simp only [hAdef, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      rw [smul_comm]
    exact h
  have hM0 : ∀ t, (M t).trace = 0 := by
    intro t
    rw [hMdef, Matrix.trace_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm (Hm i), sub_self, smul_zero]
  set C : ℝ := ∑ i, 4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖Hm i a b‖) with hC
  have hbound : ∀ t r, 0 < r →
      ‖dFr (SharpQMix.ensembleMix p ρ Hm t) (M t) r‖ ≤ C * (1 / (Real.sqrt r * (1 + r))) := by
    intro t r hr
    rw [hMdef, dFr_sum, hC, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    exact dFr_bound _ (A i t) (Hm i) (hω t) (hω1 t) (hA i t) (hωA i t) r hr
  have key := entropy_hasDerivAt_gen (fun t => SharpQMix.ensembleMix p ρ Hm t) M C hω hd hM0 hbound
  have h0 : SharpQMix.ensembleMix p ρ Hm 0 = ∑ j, (p j : ℂ) • ρ j := by
    rw [hωeq]; simp only [hAdef, evolve_zero]
  have hA0 : ∀ i, A i 0 = (p i : ℂ) • ρ i := fun i => by simp only [hAdef, evolve_zero]
  have hval : -∫ r in Set.Ioi 0, dFr (SharpQMix.ensembleMix p ρ Hm 0) (M 0) r =
      ∑ i, (-(Complex.I * (Hm i * (((p i : ℂ) • ρ i) * cfc Real.log (∑ j, (p j : ℂ) • ρ j) -
        cfc Real.log (∑ j, (p j : ℂ) • ρ j) * ((p i : ℂ) • ρ i))).trace)).re := by
    rw [hMdef]
    simp only [dFr_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_dFr _ (A i 0) (Hm i) (hω 0) (hω1 0) (hA i 0)
      (hωA i 0)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Lambda_eq _ _ (Hm i) (hω 0) (hA i 0) (hωA i 0), h0, hA0]
  rw [hval] at key
  exact key

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

/-- Weierstrass product inequality `∏ (1 − xᵢ) ≥ 1 − ∑ xᵢ`. -/
lemma weierstrass {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hS : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have : (1 - x a) * (1 - ∑ i ∈ s, x i) ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

lemma negMulLog_one_sub_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.negMulLog (1 - x) ≤ x := by
  rcases h1.lt_or_eq with h | h
  · have hpos : 0 < 1 - x := by linarith
    have hl := Real.one_sub_inv_le_log_of_pos hpos
    unfold Real.negMulLog
    have : (1 - x) * (1 - (1 - x)⁻¹) = -x := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hl hpos.le]
  · subst h; simp

/-- `∑ᵢ η(1 − pᵢ) ≤ ∑ᵢ η(pᵢ)` for a probability vector. -/
lemma sum_negMulLog_one_sub_le {k : ℕ} (p : Fin k → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∑ i, Real.negMulLog (1 - p i) ≤ ∑ i, Real.negMulLog (p i) := by
  have hle1 : ∀ i, p i ≤ 1 := fun i => by
    rw [← hp1]
    exact Finset.single_le_sum (f := p) (fun j _ => hp0 j) (Finset.mem_univ i)
  set L : Fin k → ℝ := fun i => -Real.log (1 - p i) with hL
  -- `η(1 − pᵢ) = ∑_{j ≠ i} pⱼ Lᵢ`
  have e1 : ∀ i, Real.negMulLog (1 - p i) = ∑ j ∈ Finset.univ.erase i, p j * L i := by
    intro i
    rw [← Finset.sum_mul, Real.negMulLog, hL]
    have : ∑ j ∈ Finset.univ.erase i, p j = 1 - p i := by
      rw [← hp1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    rw [this]
    ring
  -- for `pⱼ > 0`: `∑_{i ≠ j} Lᵢ ≤ −log pⱼ`
  have e2 : ∀ j, 0 < p j → ∑ i ∈ Finset.univ.erase j, L i ≤ -Real.log (p j) := by
    intro j hj
    have hlt : ∀ i ∈ Finset.univ.erase j, p i < 1 := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have : p i + p j ≤ 1 := by
        rw [← hp1]
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := p) (Finset.subset_univ {i, j})
          (fun x _ _ => hp0 x)
        rwa [Finset.sum_pair hij] at this
      linarith
    have hpos : ∀ i ∈ Finset.univ.erase j, 0 < 1 - p i := fun i hi => by linarith [hlt i hi]
    have hW := weierstrass (Finset.univ.erase j) p (fun i _ => hp0 i) (fun i _ => hle1 i)
    have hsum : 1 - ∑ i ∈ Finset.univ.erase j, p i = p j := by
      rw [← hp1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      ring
    rw [hsum] at hW
    have hprod_pos : 0 < ∏ i ∈ Finset.univ.erase j, (1 - p i) := Finset.prod_pos hpos
    have hlog := Real.log_le_log hj hW
    rw [Real.log_prod (fun i hi => (hpos i hi).ne')] at hlog
    simp only [hL, Finset.sum_neg_distrib]
    linarith
  calc ∑ i, Real.negMulLog (1 - p i) = ∑ i, ∑ j ∈ Finset.univ.erase i, p j * L i := by
        exact Finset.sum_congr rfl (fun i _ => e1 i)
    _ = ∑ j, p j * ∑ i ∈ Finset.univ.erase j, L i := by
        rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.erase j)]
        · refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
        · intro i j
          simp only [Finset.mem_univ, Finset.mem_erase, true_and, and_true]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
    _ ≤ ∑ j, Real.negMulLog (p j) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rcases (hp0 j).eq_or_lt with h | h
        · rw [← h]; simp
        · rw [Real.negMulLog]
          have := e2 j h
          nlinarith

/-- `∑ᵢ h₂(pᵢ) ≤ min (h(p) + 1) (2 h(p))` -/
lemma binEntropy_sum_le {k : ℕ} (p : Fin k → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∑ i, Real.binEntropy (p i) ≤ min (SharpQMix.shannon p + 1) (2 * SharpQMix.shannon p) := by
  have hle1 : ∀ i, p i ≤ 1 := fun i => by
    rw [← hp1]
    exact Finset.single_le_sum (f := p) (fun j _ => hp0 j) (Finset.mem_univ i)
  have e : ∑ i, Real.binEntropy (p i) = SharpQMix.shannon p + ∑ i, Real.negMulLog (1 - p i) := by
    unfold SharpQMix.shannon
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [e]
  apply le_min
  · have : ∑ i, Real.negMulLog (1 - p i) ≤ ∑ i, p i :=
      Finset.sum_le_sum (fun i _ => negMulLog_one_sub_le _ (hp0 i) (hle1 i))
    rw [hp1] at this
    linarith
  · have := sum_negMulLog_one_sub_le p hp0 hp1
    unfold SharpQMix.shannon
    linarith

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

/-- **Theorem 2 (ii), the bound**. -/
lemma part1_ii {n : Type} [Fintype n] [DecidableEq n] (k : ℕ) (p : Fin k → ℝ)
    (ρ Hm : Fin k → Matrix n n ℂ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hρ : ∀ i, SharpQMix.IsDensity (ρ i)) (hH : ∀ i, (Hm i).IsHermitian)
    (hn : ∀ i, SharpQMix.opNorm (Hm i) ≤ 1) :
    ∃ Λ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (SharpQMix.ensembleMix p ρ Hm t)) Λ 0 ∧
      |Λ| ≤ ∑ i, Real.binEntropy (p i) ∧
      ∑ i, Real.binEntropy (p i) ≤ min (SharpQMix.shannon p + 1) (2 * SharpQMix.shannon p) := by
  refine ⟨_, deriv_ensemble p ρ Hm hp0 hp1 hρ hH, ?_, binEntropy_sum_le p hp0 hp1⟩
  set B := ∑ j, (p j : ℂ) • ρ j with hB
  have hle1 : ∀ i, p i ≤ 1 := fun i => by
    rw [← hp1]
    exact Finset.single_le_sum (f := p) (fun j _ => hp0 j) (Finset.mem_univ i)
  have hA : ∀ i, ((p i : ℂ) • ρ i).PosSemidef := fun i => smul_psd_real _ (hρ i).1 _ (hp0 i)
  have hB1 : B.trace = 1 := by
    rw [hB, Matrix.trace_sum]
    simp only [Matrix.trace_smul, (hρ _).2, smul_eq_mul, mul_one]
    exact_mod_cast hp1
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  have hBA : (B - (p i : ℂ) • ρ i).PosSemidef := sum_erase_psd (fun j => (p j : ℂ) • ρ j) hA i
  have hAtr : ((p i : ℂ) • ρ i).trace.re = p i := by
    rw [Matrix.trace_smul, (hρ i).2]; simp
  have h16 := (SharpQMix.eq_16 _ B (hA i) hBA hB1 (p i) hAtr).1
  have hX : ((p i : ℂ) • ρ i) * cfc Real.log B - cfc Real.log B * ((p i : ℂ) • ρ i) =
      SharpQMix.comm ((p i : ℂ) • ρ i) (SharpQMix.matLog B) := rfl
  rw [hX]
  have hb0 : 0 ≤ Real.binEntropy (p i) := Real.binEntropy_nonneg (hp0 i) (hle1 i)
  calc |(-(Complex.I * (Hm i * SharpQMix.comm ((p i : ℂ) • ρ i) (SharpQMix.matLog B)).trace)).re|
      ≤ ‖(Hm i * SharpQMix.comm ((p i : ℂ) • ρ i) (SharpQMix.matLog B)).trace‖ := by
        refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
    _ ≤ SharpQMix.opNorm (Hm i) *
          WildeQIT.traceNorm (SharpQMix.comm ((p i : ℂ) • ρ i) (SharpQMix.matLog B)) :=
        trace_mul_le _ _ (hH i)
    _ ≤ SharpQMix.opNorm (Hm i) * Real.binEntropy (p i) :=
        mul_le_mul_of_nonneg_left h16 (norm_nonneg _)
    _ ≤ 1 * Real.binEntropy (p i) := mul_le_mul_of_nonneg_right (hn i) hb0
    _ = Real.binEntropy (p i) := one_mul _

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

open scoped Matrix.Norms.L2Operator in
lemma opNorm_neg {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) :
    SharpQMix.opNorm (-H) = SharpQMix.opNorm H := by
  show ‖-H‖ = ‖H‖
  exact norm_neg H

/-- **Theorem 2 (ii), optimality of the prefactor `2`**. -/
lemma part2_ii (c : ℝ) (hc : c < 2) :
    ∃ (m k : ℕ) (p : Fin k → ℝ) (ρ Hm : Fin k → Matrix (Fin m) (Fin m) ℂ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, SharpQMix.IsDensity (ρ i)) ∧
      (∀ i, (Hm i).IsHermitian) ∧ (∀ i, SharpQMix.opNorm (Hm i) ≤ 1) ∧
      ∃ Λ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (SharpQMix.ensembleMix p ρ Hm t))
        Λ 0 ∧ c * SharpQMix.shannon p < |Λ| := by
  obtain ⟨hfam, -, -, hlim⟩ := SharpQMix.eq_17_19
  set c' := max (c / 2) 0 with hc'def
  have hc' : c' < 1 := max_lt (by linarith) one_pos
  have hev := hlim.eventually (lt_mem_nhds hc')
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (2 / 3) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε, hr, hε0, hε23⟩ := (hev.and hev2).exists
  obtain ⟨-, hApsd, hBA, hB1, hAtr, -, h00, h11, -, -, hden2, -, hden1, -⟩ := hfam ε hε0 hε23
  set A := SharpQMix.Aeps ε with hAdef
  set B := SharpQMix.Beps ε with hBdef
  set X := SharpQMix.comm A (SharpQMix.matLog B) with hXdef
  have hε1 : ε < 1 := by linarith
  have hh2 : 0 < Real.binEntropy ε := Real.binEntropy_pos hε0 hε1
  have htn : c' * Real.binEntropy ε < WildeQIT.traceNorm X := (lt_div_iff₀ hh2).mp hr
  have hAh : Aᴴ = A := hApsd.1
  have hLh : (SharpQMix.matLog B)ᴴ = SharpQMix.matLog B := by
    have h : IsSelfAdjoint (SharpQMix.matLog B) := cfc_predicate Real.log B
    rw [← Matrix.star_eq_conjTranspose]
    exact h.star_eq
  have hXh : Xᴴ = -X := by
    rw [hXdef]
    unfold SharpQMix.comm
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAh, hLh]
    abel
  have h10 : X 1 0 = -star (X 0 1) := by
    have h := congrArg (fun M => M 0 1) hXh
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    rw [← star_star (X 1 0), h, star_neg]
  have htn2 : WildeQIT.traceNorm X = 2 * ‖X 0 1‖ := traceNorm_two X h00 h11 h10
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hz : X 0 1 ≠ 0 := by
    intro h0
    rw [htn2, h0, norm_zero, mul_zero] at htn
    nlinarith
  set ρ₁ : Matrix (Fin 2) (Fin 2) ℂ := (((1 - ε)⁻¹ : ℝ) : ℂ) • (B - A) with hρ₁
  set ρ₂ : Matrix (Fin 2) (Fin 2) ℂ := ((ε⁻¹ : ℝ) : ℂ) • A with hρ₂
  set H := Hopt (X 0 1) with hHdef
  set p : Fin 2 → ℝ := ![1 - ε, ε] with hp
  set ρ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![ρ₁, ρ₂] with hρ
  set Hm : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![-H, H] with hHm
  have hp0 : ∀ i, 0 ≤ p i := by
    intro i; fin_cases i <;> simp [hp] <;> linarith
  have hp1 : ∑ i, p i = 1 := by simp [hp, Fin.sum_univ_two]
  have hρd : ∀ i, SharpQMix.IsDensity (ρ i) := by
    intro i; fin_cases i
    · exact hden1
    · exact hden2
  have hHh : ∀ i, (Hm i).IsHermitian := by
    intro i; fin_cases i
    · exact (Hopt_herm _).neg
    · exact Hopt_herm _
  have hHn : ∀ i, SharpQMix.opNorm (Hm i) ≤ 1 := by
    intro i; fin_cases i
    · show SharpQMix.opNorm (-H) ≤ 1
      rw [opNorm_neg, Hopt_opNorm _ hz]
    · show SharpQMix.opNorm H ≤ 1
      rw [Hopt_opNorm _ hz]
  refine ⟨2, 2, p, ρ, Hm, hp0, hp1, hρd, hHh, hHn, ?_⟩
  have hd := deriv_ensemble p ρ Hm hp0 hp1 hρd hHh
  have e2 : (ε : ℂ) • ρ₂ = A := by
    rw [hρ₂, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hε0.ne', Complex.ofReal_one, one_smul]
  have e1 : ((1 - ε : ℝ) : ℂ) • ρ₁ = B - A := by
    have : (1 - ε) ≠ 0 := by linarith
    rw [hρ₁, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ this, Complex.ofReal_one, one_smul]
  have hsumB : ∑ j, (p j : ℂ) • ρ j = B := by
    rw [Fin.sum_univ_two]
    simp only [hp, hρ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e1, e2, sub_add_cancel]
  rw [hsumB, Fin.sum_univ_two] at hd
  simp only [hp, hρ, hHm, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  rw [e1, e2] at hd
  refine ⟨_, hd, ?_⟩
  -- the two terms coincide
  have hcommB : (B - A) * cfc Real.log B - cfc Real.log B * (B - A) = -X := by
    have hBc : B * cfc Real.log B = cfc Real.log B * B :=
      ((Commute.refl B).cfc_real Real.log).eq.symm
    rw [hXdef]
    unfold SharpQMix.comm SharpQMix.matLog
    rw [Matrix.sub_mul, Matrix.mul_sub, hBc]
    abel
  have hX' : A * cfc Real.log B - cfc Real.log B * A = X := rfl
  rw [hcommB, hX', Matrix.neg_mul, Matrix.mul_neg, neg_neg, trace_Hopt X h00 h11 h10 hz]
  have hsh : SharpQMix.shannon p = Real.binEntropy ε := by
    unfold SharpQMix.shannon
    rw [Fin.sum_univ_two]
    simp only [hp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
  rw [hsh]
  have h4 : |-(2 * ‖X 0 1‖) + -(2 * ‖X 0 1‖)| = 2 * WildeQIT.traceNorm X := by
    rw [htn2, ← neg_add, abs_neg, abs_of_nonneg (by positivity)]
    ring
  rw [h4]
  have : c * Real.binEntropy ε ≤ 2 * c' * Real.binEntropy ε := by
    apply mul_le_mul_of_nonneg_right _ hh2.le
    have := le_max_left (c / 2) 0
    linarith
  nlinarith

end LC


open Matrix
open scoped ComplexOrder

/-- **Theorem 2 (ii)** of arXiv:2609.39814: existence of the mixing rate of a general ensemble,
`|Λ| ≤ ∑ h₂(pᵢ) ≤ min (h + 1) (2h)` (`LC.part1_ii`), and optimality of the prefactor `2`
(`LC.part2_ii`). -/
theorem solution :
    (∀ {n : Type} [Fintype n] [DecidableEq n] (k : ℕ) (p : Fin k → ℝ) (ρ Hm : Fin k → Matrix n n ℂ),
      (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, SharpQMix.IsDensity (ρ i)) →
      (∀ i, (Hm i).IsHermitian) → (∀ i, SharpQMix.opNorm (Hm i) ≤ 1) →
      ∃ Λ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy
          (SharpQMix.ensembleMix p ρ Hm t)) Λ 0 ∧
        |Λ| ≤ ∑ i, Real.binEntropy (p i) ∧
        ∑ i, Real.binEntropy (p i) ≤ min (SharpQMix.shannon p + 1) (2 * SharpQMix.shannon p)) ∧
    (∀ c : ℝ, c < 2 →
      ∃ (m k : ℕ) (p : Fin k → ℝ) (ρ Hm : Fin k → Matrix (Fin m) (Fin m) ℂ),
        (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, SharpQMix.IsDensity (ρ i)) ∧
        (∀ i, (Hm i).IsHermitian) ∧ (∀ i, SharpQMix.opNorm (Hm i) ≤ 1) ∧
        ∃ Λ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy
            (SharpQMix.ensembleMix p ρ Hm t)) Λ 0 ∧
          c * SharpQMix.shannon p < |Λ|) :=
  ⟨fun k p ρ Hm hp0 hp1 hρ hH hn => LC.part1_ii k p ρ Hm hp0 hp1 hρ hH hn,
    fun c hc => LC.part2_ii c hc⟩
