-- Prove2me | solution 1 for GMFGLearn.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:10:00.856586+00:00
-- url     : https://prove2.me/submissions/6767ed91-4a80-4462-94fb-184086cd7eb9

import Mathlib
import Definitions.hex_5e.hex_f4.Def_GMFGLearn_Smoothing

open GMFGLearn

namespace GMFGLearnAux

theorem quot_deriv (e Z d Z' : ℝ) (hZ : Z ≠ 0) :
    (e * d * Z - e * Z') / Z ^ 2 = e / Z * (d - Z' / Z) := by
  field_simp

theorem hasDeriv_soft {n : ℕ} (v d : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (v i + t * d i) / ∑ j, Real.exp (v j + t * d j))
      (Real.exp (v i + t * d i) / (∑ j, Real.exp (v j + t * d j)) *
        (d i - ∑ j, Real.exp (v j + t * d j) / (∑ k, Real.exp (v k + t * d k)) * d j)) t := by
  have hZ : 0 < ∑ j, Real.exp (v j + t * d j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
  have he : ∀ j, HasDerivAt (fun t : ℝ => Real.exp (v j + t * d j))
      (Real.exp (v j + t * d j) * d j) t := fun j => by
    have h1 : HasDerivAt (fun t : ℝ => v j + t * d j) (d j) t := by
      have h0 := ((hasDerivAt_id t).mul_const (d j)).const_add (v j)
      rw [one_mul] at h0
      exact h0
    exact h1.exp
  have hs : HasDerivAt (fun t : ℝ => ∑ j, Real.exp (v j + t * d j))
      (∑ j, Real.exp (v j + t * d j) * d j) t := HasDerivAt.fun_sum fun j _ => he j
  have hq := (he i).div hs hZ.ne'
  have e1 : ∑ j, Real.exp (v j + t * d j) / (∑ k, Real.exp (v k + t * d k)) * d j =
      (∑ j, Real.exp (v j + t * d j) * d j) / ∑ k, Real.exp (v k + t * d k) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1, ← quot_deriv _ _ _ _ hZ.ne']
  exact hq

theorem cs_bound {n : ℕ} (s a d : Fin n → ℝ) (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∑ i, s i = 1) :
    |∑ i, a i * (s i * (d i - ∑ j, s j * d j))| ≤
      Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, d i ^ 2) := by
  have hsle : ∀ i, s i ≤ 1 := fun i => by
    rw [← hs1]
    exact Finset.single_le_sum (fun j _ => hs0 j) (Finset.mem_univ i)
  set m := ∑ j, s j * d j with hm
  have hb : ∑ i, (s i * (d i - m)) ^ 2 ≤ ∑ i, d i ^ 2 := by
    have h1 : ∑ i, (s i * (d i - m)) ^ 2 ≤ ∑ i, s i * (d i - m) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [hs0 i, hsle i]) (sq_nonneg _)
    have h2 : ∑ i, s i * (d i - m) ^ 2 = ∑ i, s i * d i ^ 2 - m ^ 2 := by
      have e : ∀ i, s i * (d i - m) ^ 2 = s i * d i ^ 2 - 2 * m * (s i * d i) + m ^ 2 * s i :=
        fun i => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, ← hm]
      ring
    have h3 : ∑ i, s i * d i ^ 2 ≤ ∑ i, d i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_of_le_one_left (sq_nonneg _) (hsle i)
    nlinarith [sq_nonneg m]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i => s i * (d i - m))
  have h4 : (∑ i, a i * (s i * (d i - m))) ^ 2 ≤ (∑ i, a i ^ 2) * ∑ i, d i ^ 2 :=
    le_trans hcs (mul_le_mul_of_nonneg_left hb (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have h5 := Real.abs_le_sqrt h4
  rwa [Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h5

theorem soft_lip {n : ℕ} (u v : Fin n → ℝ) :
    Real.sqrt (∑ i, (Real.exp (u i) / (∑ j, Real.exp (u j)) -
        Real.exp (v i) / ∑ j, Real.exp (v j)) ^ 2) ≤
      Real.sqrt (∑ i, (u i - v i) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set a : Fin n → ℝ := fun i => Real.exp (u i) / (∑ j, Real.exp (u j)) -
    Real.exp (v i) / ∑ j, Real.exp (v j) with ha
  set d : Fin n → ℝ := fun i => u i - v i with hd
  set φ : ℝ → ℝ := fun t =>
    ∑ i, a i * (Real.exp (v i + t * d i) / ∑ j, Real.exp (v j + t * d j)) with hφ
  have i0 : Fin n := ⟨0, hn⟩
  have hZ : ∀ t : ℝ, 0 < ∑ j, Real.exp (v j + t * d j) := fun t =>
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i0, Finset.mem_univ i0⟩
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      (∑ i, a i * (Real.exp (v i + t * d i) / (∑ j, Real.exp (v j + t * d j)) *
        (d i - ∑ j, Real.exp (v j + t * d j) / (∑ k, Real.exp (v k + t * d k)) * d j))) t :=
    fun t => HasDerivAt.fun_sum fun i _ => (hasDeriv_soft v d i t).const_mul (a i)
  have hbound : ∀ t ∈ (Set.univ : Set ℝ),
      ‖∑ i, a i * (Real.exp (v i + t * d i) / (∑ j, Real.exp (v j + t * d j)) *
        (d i - ∑ j, Real.exp (v j + t * d j) / (∑ k, Real.exp (v k + t * d k)) * d j))‖ ≤
      Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, d i ^ 2) := by
    intro t _
    rw [Real.norm_eq_abs]
    refine cs_bound (fun i => Real.exp (v i + t * d i) / ∑ j, Real.exp (v j + t * d j)) a d
      (fun i => div_nonneg (Real.exp_pos _).le (hZ t).le) ?_
    rw [← Finset.sum_div, div_self (hZ t).ne']
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hderiv t).hasDerivWithinAt) hbound (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
  have h1 : φ 1 - φ 0 = ∑ i, a i ^ 2 := by
    have e1 : ∀ i, v i + 1 * d i = u i := fun i => by simp [hd]
    have e0 : ∀ i, v i + 0 * d i = v i := fun i => by simp
    simp only [hφ, e1, e0, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
  rw [h1, sub_zero, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hmv
  have hA0 : 0 ≤ Real.sqrt (∑ i, a i ^ 2) := Real.sqrt_nonneg _
  have hD0 : 0 ≤ Real.sqrt (∑ i, d i ^ 2) := Real.sqrt_nonneg _
  have hAA : Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, a i ^ 2) = ∑ i, a i ^ 2 :=
    Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rcases eq_or_lt_of_le hA0 with h0 | hpos
  · rw [← h0]
    exact hD0
  · exact le_of_mul_le_mul_left (by rw [hAA]; exact hmv) hpos

end GMFGLearnAux

theorem solution (n : ℕ) (c : ℝ) (h : ℝ → ℝ)
    (hh : ∀ a b : ℝ, b ≤ a → h a - h b ≤ c * (a - b) ∧ h b - h a ≤ c * (a - b))
    (x y : Fin n → ℝ) :
    l2 (softmaxH h x - softmaxH h y) ≤ c * l2 (x - y) := by
  have hc : 0 ≤ c := by
    have := hh 1 0 (by norm_num)
    linarith [this.1, this.2]
  have habs : ∀ i, (h (x i) - h (y i)) ^ 2 ≤ (c * (x i - y i)) ^ 2 := by
    intro i
    rcases le_total (y i) (x i) with hle | hle
    · have := hh (x i) (y i) hle
      exact sq_le_sq' (by linarith [this.2]) this.1
    · have := hh (y i) (x i) hle
      have e : (c * (x i - y i)) ^ 2 = (c * (y i - x i)) ^ 2 := by ring
      rw [e]
      exact sq_le_sq' (by linarith [this.1]) this.2
  have h1 := GMFGLearnAux.soft_lip (fun i => h (x i)) (fun i => h (y i))
  have h2 : Real.sqrt (∑ i, (h (x i) - h (y i)) ^ 2) ≤ c * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    calc Real.sqrt (∑ i, (h (x i) - h (y i)) ^ 2)
        ≤ Real.sqrt (∑ i, (c * (x i - y i)) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => habs i)
      _ = c * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
          simp only [mul_pow, ← Finset.mul_sum]
          rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  simpa [l2, softmaxH] using le_trans h1 h2
