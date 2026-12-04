-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.tomography_phase_component_accuracy
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T17:41:08.381526+00:00
-- url     : https://prove2.me/submissions/16250fbb-137b-422e-9a32-f15d26385b64

import Mathlib

set_option autoImplicit false
theorem solution
    {ι : Type} [Fintype ι] {n : ℕ} (e : Fin n ↪ ι)
    (w : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℂ ι)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hreal : ∀ i, u (e i) = (w i : ℂ))
    (τ : ℝ) (hτ : 0 ≤ τ) (hτ' : τ < 1) (hfid : 1-τ ≤ ‖inner ℂ u v‖) :
    ∃ α β : ℝ, α^2+β^2=1 ∧
      ‖(WithLp.toLp 2 fun i : Fin n => (v (e i)).re) - α • w‖ ≤ Real.sqrt (2*τ) ∧
      ‖(WithLp.toLp 2 fun i : Fin n => (v (e i)).im) - β • w‖ ≤ Real.sqrt (2*τ) := by
  classical
  let c := inner ℂ u v
  have hc : 0 < ‖c‖ := by
    change 1-τ ≤ ‖c‖ at hfid
    linarith
  let a : ℂ := c / (‖c‖ : ℂ)
  have ha : ‖a‖ = 1 := by
    change ‖c / (‖c‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, div_self hc.ne']
  have hinner : inner ℂ v (a • u) = (‖c‖ : ℂ) := by
    have hconj : star c = inner ℂ v u := inner_conj_symm v u
    rw [inner_smul_right, ← hconj]
    change (c / (‖c‖ : ℂ)) * star c = _
    have hm : c * star c = (Complex.normSq c : ℂ) := Complex.mul_conj c
    rw [div_mul_eq_mul_div, hm, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hn0 : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp
  have hnorma : ‖a • u‖ = 1 := by rw [norm_smul, ha, hu, one_mul]
  let d := v - a • u
  have hsq : ‖d‖^2 ≤ 2*τ := by
    have h := @norm_sub_mul_self ℂ _ _ _ _ v (a • u)
    rw [hv, hnorma, hinner] at h
    change ‖d‖ * ‖d‖ = 1 * 1 - 2*‖c‖ + 1 * 1 at h
    nlinarith
  have hd : ‖d‖ ≤ Real.sqrt (2*τ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (by positivity)]
  have hproj (f : ℂ → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖) :
      ‖(WithLp.toLp 2 fun i : Fin n => f (d (e i)) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖d‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin n, ‖f (d (e i))‖^2) ≤ ∑ j : ι, ‖d j‖^2
    calc
      _ ≤ ∑ i : Fin n, ‖d (e i)‖^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (by simpa only [Real.norm_eq_abs] using hf (d (e i)))
      _ = ∑ j ∈ Finset.univ.map e, ‖d j‖^2 := by rw [Finset.sum_map]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hre : (WithLp.toLp 2 fun i : Fin n => (v (e i)).re) - a.re • w =
      (WithLp.toLp 2 fun i : Fin n => (d (e i)).re) := by
    ext i
    change (v (e i)).re - a.re * w i = (v (e i) - a * u (e i)).re
    rw [hreal]
    simp [Complex.mul_re]
  have him : (WithLp.toLp 2 fun i : Fin n => (v (e i)).im) - a.im • w =
      (WithLp.toLp 2 fun i : Fin n => (d (e i)).im) := by
    ext i
    change (v (e i)).im - a.im * w i = (v (e i) - a * u (e i)).im
    rw [hreal]
    simp [Complex.mul_im, mul_comm]
  refine ⟨a.re,a.im,?_,?_,?_⟩
  · have hh := Complex.sq_norm_sub_sq_re a
    rw [ha] at hh
    linarith
  · rw [hre]
    exact (hproj Complex.re Complex.abs_re_le_norm).trans hd
  · rw [him]
    exact (hproj Complex.im Complex.abs_im_le_norm).trans hd
