-- Prove2me | solution 1 for RainsSep.Distill.coefficient_lp_tends_to_zero
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:14:00.347256+00:00
-- url     : https://prove2.me/submissions/144a4747-a3cc-4b9b-aae1-93e00e178724

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

open QAlgorithms Filter Finset
open scoped BigOperators Topology

set_option autoImplicit false

private theorem weighted_log_two_mul (p : ℝ) (hp : 0 ≤ p) :
    p * Real.log (2 * p) = p * Real.log 2 + p * Real.log p := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  · rw [Real.log_mul (by norm_num) h.ne', mul_add]

private theorem le_exp_log_of_nonneg (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.exp (Real.log x) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  · rw [Real.exp_log h]

private theorem exists_exponential_tilt (p a d : ℝ) (h : p * a + (1 - p) * d < 0) :
    ∃ t : ℝ, 0 < t ∧ p * Real.exp (t * a) + (1 - p) * Real.exp (t * d) < 1 := by
  let g : ℝ → ℝ := fun t => p * Real.exp (t * a) + (1 - p) * Real.exp (t * d) - 1
  have hderiv : HasDerivAt g (p * a + (1 - p) * d) 0 := by
    simpa [g] using
      ((((hasDerivAt_id (0 : ℝ)).mul_const a).exp.const_mul p).add
        (((hasDerivAt_id (0 : ℝ)).mul_const d).exp.const_mul (1 - p))).sub_const 1
  have hg : deriv g 0 < 0 := hderiv.deriv ▸ h
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg hg (by simp [g])
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 ∧ 0 < t := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hsign, self_mem_nhdsWithin]
      with t ht (htpos : 0 < t)
    exact ⟨sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr htpos))), htpos⟩
  obtain ⟨t, ht, htpos⟩ := hright.exists
  exact ⟨t, htpos, sub_neg.mp ht⟩

theorem solution (f : ℝ) (hf0 : 1 / 2 ≤ f) (hf1 : f ≤ 1) (R : ℝ)
    (hR : 1 - binEntropy2 f < R) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ b : ℕ → ℝ,
      (∀ i ≤ n, 0 ≤ b i ∧ b i ≤ (n.choose i : ℝ) * 3 ^ i) →
      ∑ i ∈ Finset.range (n + 1), b i * (1 / 2 : ℝ) ^ (n - i) * (1 / 6 : ℝ) ^ i ≤
        (2 : ℝ) ^ (-((n : ℝ) * R)) →
      ∑ i ∈ Finset.range (n + 1), b i * f ^ (n - i) * ((1 - f) / 3) ^ i ≤ ε := by
  have hf : 0 ≤ f := by linarith
  have hq : 0 ≤ 1 - f := sub_nonneg.mpr hf1
  let u := Real.log (2 * f)
  let v := Real.log (2 * (1 - f))
  let rate := Real.log 2 * R
  have hmean : f * u + (1 - f) * v < rate := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hR' : Real.log 2 - Real.binEntropy f < R * Real.log 2 := by
      apply (div_lt_iff₀ hlog).mp
      rwa [← one_sub_div (ne_of_gt hlog)]
    dsimp [u, v, rate]
    rw [weighted_log_two_mul f hf, weighted_log_two_mul (1 - f) hq]
    simp only [Real.binEntropy, Real.log_inv] at hR'
    linarith
  obtain ⟨s, hsmean, hsrate⟩ := exists_between hmean
  obtain ⟨t, ht, htbound⟩ := exists_exponential_tilt f (u - s) (v - s) (by linarith)
  let F := f * Real.exp (t * (u - s))
  let G := (1 - f) * Real.exp (t * (v - s))
  have hFG : 0 ≤ F + G := add_nonneg (mul_nonneg hf (Real.exp_nonneg _))
    (mul_nonneg hq (Real.exp_nonneg _))
  have hlim : Tendsto (fun n : ℕ => Real.exp (s - rate) ^ n + (F + G) ^ n) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr
        (sub_neg.mpr hsrate))).add (tendsto_pow_atTop_nhds_zero_of_lt_one hFG htbound)
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hε))
  refine ⟨N, fun n hn b hb hbudget => ?_⟩
  let c (i : ℕ) := b i / 3 ^ i
  let P (i : ℕ) := c i * f ^ (n - i) * (1 - f) ^ i
  let Q (i : ℕ) := c i * (1 / 2 : ℝ) ^ n
  let T (i : ℕ) := (n.choose i : ℝ) * F ^ (n - i) * G ^ i
  have hP (i : ℕ) : b i * f ^ (n - i) * ((1 - f) / 3) ^ i = P i := by
    simp only [P, c, div_pow]
    ring
  have hhalf (i : ℕ) (hi : i ≤ n) :
      (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - i) * (1 / 2 : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  have hQ (i : ℕ) (hi : i ≤ n) :
      b i * (1 / 2 : ℝ) ^ (n - i) * (1 / 6 : ℝ) ^ i = Q i := by
    rw [show (1 / 6 : ℝ) = (1 / 2) / 3 by norm_num, div_pow (1 / 2 : ℝ) 3 i]
    dsimp [Q, c]
    rw [hhalf i hi]
    ring
  simp_rw [hP]
  have hQsum : ∑ i ∈ range (n + 1), Q i ≤ 2 ^ (-((n : ℝ) * R)) := by
    rwa [← sum_congr rfl (fun i hi => hQ i (by simpa using mem_range.mp hi))]
  have hTsum : ∑ i ∈ range (n + 1), T i = (F + G) ^ n := by
    rw [add_comm F G, add_pow]
    apply sum_congr rfl
    intro i _
    dsimp [T]
    ring
  calc
    ∑ i ∈ range (n + 1), P i
        ≤ ∑ i ∈ range (n + 1), (Real.exp ((n : ℝ) * s) * Q i + T i) := by
      apply sum_le_sum
      intro i hi
      have hin : i ≤ n := by simpa using mem_range.mp hi
      have hcast : ((n - i : ℕ) : ℝ) + (i : ℝ) = n := by rw [Nat.cast_sub hin]; ring
      have hcn : 0 ≤ c i := div_nonneg (hb i hin).1 (by positivity)
      have hcc : c i ≤ n.choose i := (div_le_iff₀ (by positivity)).mpr (hb i hin).2
      have hQn : 0 ≤ Q i := mul_nonneg hcn (by positivity)
      have hTn : 0 ≤ T i := by
        dsimp [T, F, G]
        positivity
      -- Below the threshold use the budget; above it use the tilted binomial mass.
      let L := ((n - i : ℕ) : ℝ) * u + (i : ℝ) * v
      by_cases hL : L ≤ (n : ℝ) * s
      · have hratio : P i ≤ Real.exp L * Q i := by
          have hx : f ≤ (1 / 2 : ℝ) * Real.exp u := by
            dsimp [u]
            linarith [le_exp_log_of_nonneg (2 * f) (by positivity)]
          have hy : 1 - f ≤ (1 / 2 : ℝ) * Real.exp v := by
            dsimp [v]
            linarith [le_exp_log_of_nonneg (2 * (1 - f)) (by positivity)]
          calc
            P i ≤ c i * ((1 / 2 : ℝ) * Real.exp u) ^ (n - i) *
                ((1 / 2 : ℝ) * Real.exp v) ^ i := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf hx _) hcn)
                (pow_le_pow_left₀ hq hy _) (by positivity) (by positivity)
            _ = Real.exp L * Q i := by
              dsimp [L, Q]
              rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, mul_pow, mul_pow]
              rw [hhalf i hin]
              ring
        exact (hratio.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hL) hQn)).trans
          (le_add_of_nonneg_right hTn)
      · have hL' : 0 ≤ t * (L - (n : ℝ) * s) := by
          exact mul_nonneg ht.le (sub_nonneg.mpr (le_of_not_ge hL))
        have htilt : 1 ≤ Real.exp (t * (L - (n : ℝ) * s)) := Real.one_le_exp hL'
        have hweight : P i ≤ (n.choose i : ℝ) * f ^ (n - i) * (1 - f) ^ i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (by positivity)) (by positivity)
        calc
          P i ≤ ((n.choose i : ℝ) * f ^ (n - i) * (1 - f) ^ i) *
              Real.exp (t * (L - (n : ℝ) * s)) := by
            exact hweight.trans (le_mul_of_one_le_right (by positivity) htilt)
          _ = T i := by
            have hexponent : t * (L - (n : ℝ) * s) =
                ((n - i : ℕ) : ℝ) * (t * (u - s)) + (i : ℝ) * (t * (v - s)) := by
              dsimp [L]
              rw [← hcast]
              ring
            dsimp [T, F, G]
            rw [hexponent, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, mul_pow, mul_pow]
            ring
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) hQn)
    _ = Real.exp ((n : ℝ) * s) * (∑ i ∈ range (n + 1), Q i) + (F + G) ^ n := by
      rw [sum_add_distrib, ← mul_sum, hTsum]
    _ ≤ Real.exp ((n : ℝ) * s) * (2 : ℝ) ^ (-((n : ℝ) * R)) + (F + G) ^ n := by
      exact add_le_add (mul_le_mul_of_nonneg_left hQsum (Real.exp_nonneg _)) le_rfl
    _ = Real.exp (s - rate) ^ n + (F + G) ^ n := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, ← Real.exp_nat_mul]
      congr 2
      dsimp [rate]
      ring
    _ ≤ ε := (hN n hn).le
