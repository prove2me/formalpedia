-- Prove2me | solution 1 for FoundationsML.MultiClass.coupled_truncated_pnorm_probability_model
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:29:09.748202+00:00
-- url     : https://prove2.me/submissions/4456f6eb-ebcc-4414-b432-719270461768

import Mathlib

open Finset Real Filter Topology

namespace ZCTAux

lemma hasDerivAt_max_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ p) (p * (max x 0) ^ (p - 1)) x := by
  have hp1 : p - 1 ≠ 0 := by linarith
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, zero_rpow hp1, mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy), zero_rpow (by linarith)]
  · rw [max_self, zero_rpow hp1, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ => |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => |t| ^ (p - 1)) 0 :=
        (continuous_abs.continuousAt).rpow_const (Or.inr (by linarith))
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [zero_rpow hp1] using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards with t
    simp only [zero_add, max_self, zero_rpow (by linarith : p ≠ 0), sub_zero, smul_eq_mul,
      Real.norm_eq_abs]
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right ht, zero_rpow (by linarith), mul_zero, abs_zero]
      exact rpow_nonneg (abs_nonneg _) _
    · rw [max_eq_left ht.le, abs_of_pos ht, abs_mul, abs_inv, abs_of_pos ht,
        abs_of_pos (rpow_pos_of_pos ht _), rpow_sub ht, rpow_one]
      rw [inv_mul_eq_div]
  · rw [max_eq_left h.le]
    refine (Real.hasDerivAt_rpow_const (Or.inl h.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

end ZCTAux

open ZCTAux in
theorem solution {K : ℕ} (p p' : ℝ) (hp : 1 < p) (hp' : 1 < p') (q : Fin K → ℝ)
    (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1) (f : Fin K → ℝ)
    (hf : ∀ g : Fin K → ℝ, -∑ c, q c * f c + (1 / p) * (∑ k, (max (f k) 0) ^ p') ^ (p / p') ≤
      -∑ c, q c * g c + (1 / p) * (∑ k, (max (g k) 0) ^ p') ^ (p / p')) :
    0 < ∑ k, (max (f k) 0) ^ p' ∧
    ∀ c, q c = (∑ k, (max (f k) 0) ^ p') ^ ((p - p') / p') * (max (f c) 0) ^ (p' - 1) := by
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p' := by linarith
  set S := ∑ k, (max (f k) 0) ^ p'
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => rpow_nonneg (le_max_right _ _) _
  have hSpos : 0 < S := by
    rcases hS0.lt_or_eq with h | hSz
    · exact h
    exfalso
    have hf0 : ∀ k, f k ≤ 0 := by
      intro k
      have := (sum_eq_zero_iff_of_nonneg (fun k _ => rpow_nonneg (le_max_right (f k) 0) p')).1
        hSz.symm k (mem_univ k)
      rw [rpow_eq_zero (le_max_right _ _) hp'0.ne'] at this
      exact max_eq_right_iff.1 this
    obtain ⟨c, hc⟩ : ∃ c, 0 < q c := by
      by_contra hn; push Not at hn
      have : ∑ c, q c ≤ 0 := sum_nonpos fun c _ => hn c
      linarith
    set t := q c ^ (1 / (p - 1))
    have ht : 0 < t := rpow_pos_of_pos hc _
    set g : Fin K → ℝ := fun k => if k = c then t else 0
    have h := hf g
    have hW0 : 0 ≤ -∑ c, q c * f c + (1 / p) * S ^ (p / p') := by
      have hS : S = 0 := hSz.symm
      rw [hS, zero_rpow (div_pos hp0 hp'0).ne', mul_zero, add_zero, neg_nonneg]
      exact sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hq0 k) (hf0 k)
    have hSg : ∑ k, (max (g k) 0) ^ p' = t ^ p' := by
      simp only [g]
      rw [sum_eq_single c (fun k _ hk => by simp [hk, zero_rpow hp'0.ne']) (by simp)]
      simp [max_eq_left ht.le]
    have hqg : ∑ k, q k * g k = q c * t := by
      simp only [g, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    rw [hSg, hqg, ← rpow_mul ht.le] at h
    have e : p' * (p / p') = p := by field_simp
    rw [e] at h
    have htq : t ^ (p - 1) = q c := by
      simp only [t]; rw [← rpow_mul hc.le]
      have : 1 / (p - 1) * (p - 1) = 1 := by field_simp; exact div_self (by linarith)
      rw [this, rpow_one]
    have htp : t ^ p = q c * t := by
      rw [← htq, ← rpow_add_one ht.ne']; ring_nf
    have : -(q c * t) + 1 / p * t ^ p < 0 := by
      rw [htp]
      have hqt : 0 < q c * t := mul_pos hc ht
      have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
      nlinarith
    linarith
  refine ⟨hSpos, fun c => ?_⟩
  set H : ℝ → ℝ := fun ε => -∑ k, q k * (f k + if k = c then ε else 0) +
    (1 / p) * (∑ k, (max (f k + if k = c then ε else 0) 0) ^ p') ^ (p / p')
  have hloc : IsLocalMin H 0 := by
    refine Filter.Eventually.of_forall fun ε => ?_
    have h0 : H 0 = -∑ c, q c * f c + (1 / p) * S ^ (p / p') := by simp [H, S]
    rw [h0]; exact hf _
  have hSd : HasDerivAt (fun ε : ℝ => ∑ k, (max (f k + if k = c then ε else 0) 0) ^ p')
      (p' * (max (f c) 0) ^ (p' - 1)) 0 := by
    have hterm : ∀ k, HasDerivAt (fun ε : ℝ => (max (f k + if k = c then ε else 0) 0) ^ p')
        (if k = c then p' * (max (f c) 0) ^ (p' - 1) else 0) 0 := by
      intro k
      by_cases hk : k = c
      · subst hk
        simp only [if_true]
        have h1 := (hasDerivAt_max_rpow hp' (f k + 0)).comp (0 : ℝ)
          ((hasDerivAt_id (0:ℝ)).const_add (f k))
        simp only [add_zero, mul_one] at h1
        exact h1
      · simp only [hk, if_false, add_zero]
        exact hasDerivAt_const _ _
    have := HasDerivAt.fun_sum (u := univ) fun k _ => hterm k
    simpa [sum_ite_eq', mem_univ] using this
  have hS0' : (∑ k, (max (f k + if k = c then (0:ℝ) else 0) 0) ^ p') = S := by simp [S]
  have hpow := hSd.rpow_const (p := p / p') (Or.inl (by rw [hS0']; exact hSpos.ne'))
  rw [hS0'] at hpow
  have hlin : HasDerivAt (fun ε : ℝ => -∑ k, q k * (f k + if k = c then ε else 0)) (-q c) 0 := by
    have hterm : ∀ k, HasDerivAt (fun ε : ℝ => q k * (f k + if k = c then ε else 0))
        (if k = c then q c else 0) 0 := by
      intro k
      by_cases hk : k = c
      · subst hk; simp only [if_true]
        simpa using ((hasDerivAt_id (0:ℝ)).const_add (f k)).const_mul (q k)
      · simp only [hk, if_false, add_zero]; exact hasDerivAt_const _ _
    have := (HasDerivAt.fun_sum (u := univ) fun k _ => hterm k).fun_neg
    simpa [sum_ite_eq', mem_univ] using this
  have hH := hlin.add (hpow.const_mul (1 / p))
  have hD := hloc.hasDerivAt_eq_zero hH
  have e : p / p' - 1 = (p - p') / p' := by field_simp
  rw [e] at hD
  have : 1 / p * (p' * (max (f c) 0) ^ (p' - 1) * (p / p') * S ^ ((p - p') / p')) =
      S ^ ((p - p') / p') * (max (f c) 0) ^ (p' - 1) := by
    field_simp
  linarith
