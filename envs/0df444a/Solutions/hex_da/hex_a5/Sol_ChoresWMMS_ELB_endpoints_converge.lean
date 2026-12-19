-- Prove2me | solution 1 for ChoresWMMS.ELB.endpoints_converge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:13:40.142399+00:00
-- url     : https://prove2.me/submissions/2e50d012-f66b-47ad-ac79-8b97e030bbed

import Theorems.hex_86.hex_08.Thm_ChoresWMMS_ELB_q_tendsto_exp

open Filter Topology ChoresWMMS ChoresWMMS.ELB

theorem solution :
    Tendsto (fun t : ℕ => q t * (((t ^ 2 : ℕ) : ℝ) / (((t ^ 2 : ℕ) : ℝ) + t - 1))) atTop
        (𝓝 (Real.exp 1)) ∧
    Tendsto (fun t : ℕ => g t ^ (t - 1)) atTop (𝓝 (Real.exp 1)) := by
  have hinv : Tendsto (fun t : ℕ => (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hg : Tendsto (fun t : ℕ => g t) atTop (𝓝 1) := by
    have := hinv.const_add 1
    simpa [g] using this
  constructor
  · have hr : Tendsto (fun t : ℕ => 1 / (1 + (1 : ℝ) / t - (1 / t) * (1 / t))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℕ => 1 + (1 : ℝ) / t - (1 / t) * (1 / t)) atTop (𝓝 1) := by
        have := ((hinv.const_add 1).sub (hinv.mul hinv))
        simpa using this
      have := h1.inv₀ (by norm_num)
      simpa [one_div] using this
    have hq := q_tendsto_exp
    have := hq.mul hr
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    congr 1
    push_cast
    have hden : (t : ℝ) ^ 2 + t - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      nlinarith
    field_simp
  · have hq := q_tendsto_exp
    have := hq.mul (hg.pow 2)
    rw [one_pow, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with t ht
    show g t ^ (t - 3) * g t ^ 2 = g t ^ (t - 1)
    rw [← pow_add]; congr 1; omega
