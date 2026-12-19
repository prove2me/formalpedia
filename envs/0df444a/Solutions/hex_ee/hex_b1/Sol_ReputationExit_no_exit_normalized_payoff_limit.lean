-- Prove2me | solution 1 for ReputationExit.no_exit_normalized_payoff_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:49:13.8019+00:00
-- url     : https://prove2.me/submissions/2e3a71df-cfb3-400c-a480-e1b62a048d3d

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false



namespace ReputationExit.ABLAux

open Filter Topology Finset

lemma S_abs_le (x : ℕ → ℝ) (B : ℝ) (hB : ∀ t, |x t| ≤ B) (n : ℕ) :
    |∑ t ∈ range n, x t| ≤ n * B := by
  calc |∑ t ∈ range n, x t| ≤ ∑ t ∈ range n, |x t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ range n, B := sum_le_sum (fun t _ => hB t)
    _ = n * B := by simp

lemma geom_succ (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    HasSum (fun n : ℕ => δ ^ n * ((n : ℝ) + 1)) (1 / (1 - δ) ^ 2) := by
  have hn : ‖δ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h1' := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 := hasSum_geometric_of_lt_one h0 h1
  have h3 := h1'.add h2
  have e1 : (fun n : ℕ => δ ^ n * ((n : ℝ) + 1)) = fun n : ℕ => (n : ℝ) * δ ^ n + δ ^ n := by
    funext n; ring
  have hne : (1 - δ) ≠ 0 := by linarith
  have e2 : (1 : ℝ) / (1 - δ) ^ 2 = δ / (1 - δ) ^ 2 + (1 - δ)⁻¹ := by
    field_simp; ring
  rw [e1, e2]; exact h3

/-- Summation by parts: `∑ δ^n x_n = (1-δ) ∑ δ^n S_{n+1}`. -/
lemma sbp (x : ℕ → ℝ) (δ : ℝ) (T : ℝ)
    (hT1 : HasSum (fun n : ℕ => δ ^ n * ∑ t ∈ range (n + 1), x t) T) :
    HasSum (fun n : ℕ => δ ^ n * x n) ((1 - δ) * T) := by
  have hT2 : HasSum (fun n : ℕ => δ ^ n * ∑ t ∈ range n, x t) (δ * T) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
      Finset.range_zero, Finset.sum_empty, sub_zero]
    have h := hT1.mul_left δ
    have e : (fun n : ℕ => δ ^ (n + 1) * ∑ t ∈ range (n + 1), x t) =
        fun n : ℕ => δ * (δ ^ n * ∑ t ∈ range (n + 1), x t) := by
      funext n; ring
    rw [e]; exact h
  have h3 := hT1.sub hT2
  rw [show (1 - δ) * T = T - δ * T by ring]
  have e : (fun n : ℕ => δ ^ n * x n) =
      fun n : ℕ => δ ^ n * ∑ t ∈ range (n + 1), x t - δ ^ n * ∑ t ∈ range n, x t := by
    funext n; rw [Finset.sum_range_succ]; ring
  rw [e]; exact h3

/-- Quantitative bound: if `|S_n| ≤ ε n + C` for all `n`, then
`|(1-δ) ∑ δ^n x_n| ≤ ε + (1-δ) C`. -/
lemma quant (x : ℕ → ℝ) (ε C : ℝ) (hε : 0 ≤ ε)
    (hS : ∀ n : ℕ, |∑ t ∈ range n, x t| ≤ ε * n + C)
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    |(1 - δ) * ∑' t, δ ^ t * x t| ≤ ε + (1 - δ) * C := by
  have hg := geom_succ δ h0 h1
  have hgeo := hasSum_geometric_of_lt_one h0 h1
  have hG : HasSum (fun n : ℕ => ε * (δ ^ n * ((n : ℝ) + 1)) + C * δ ^ n)
      (ε * (1 / (1 - δ) ^ 2) + C * (1 - δ)⁻¹) :=
    (hg.mul_left ε).add (hgeo.mul_left C)
  have hbd : ∀ n : ℕ, |δ ^ n * ∑ t ∈ range (n + 1), x t| ≤
      ε * (δ ^ n * ((n : ℝ) + 1)) + C * δ ^ n := by
    intro n
    rw [abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
    have h := hS (n + 1)
    push_cast at h
    calc δ ^ n * |∑ t ∈ range (n + 1), x t| ≤ δ ^ n * (ε * ((n : ℝ) + 1) + C) :=
          mul_le_mul_of_nonneg_left h (pow_nonneg h0 n)
      _ = ε * (δ ^ n * ((n : ℝ) + 1)) + C * δ ^ n := by ring
  have hsum : Summable (fun n : ℕ => δ ^ n * ∑ t ∈ range (n + 1), x t) := by
    refine Summable.of_norm_bounded hG.summable (fun n => ?_)
    rw [Real.norm_eq_abs]; exact hbd n
  set T := ∑' n, δ ^ n * ∑ t ∈ range (n + 1), x t with hT
  have hT1 : HasSum (fun n : ℕ => δ ^ n * ∑ t ∈ range (n + 1), x t) T := hsum.hasSum
  have hv := sbp x δ T hT1
  rw [hv.tsum_eq]
  have hTle : |T| ≤ ε * (1 / (1 - δ) ^ 2) + C * (1 - δ)⁻¹ := by
    rw [abs_le]; constructor
    · have := hasSum_le (fun n => (abs_le.mp (hbd n)).1) hG.neg hT1
      linarith
    · exact hasSum_le (fun n => (abs_le.mp (hbd n)).2) hT1 hG
  have hpos : 0 < 1 - δ := by linarith
  have e : (1 - δ) * ((1 - δ) * T) = (1 - δ) ^ 2 * T := by ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc (1 - δ) ^ 2 * |T| ≤ (1 - δ) ^ 2 * (ε * (1 / (1 - δ) ^ 2) + C * (1 - δ)⁻¹) :=
        mul_le_mul_of_nonneg_left hTle (by positivity)
    _ = ε + (1 - δ) * C := by field_simp

/-- Cesàro-to-Abel for a bounded sequence with Cesàro mean `0`. -/
lemma abel_zero (x : ℕ → ℝ) (B : ℝ) (hB : ∀ t, |x t| ≤ B)
    (hc : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ range n, x t) atTop (𝓝 0)) :
    Tendsto (fun δ : ℝ => (1 - δ) * ∑' t, δ ^ t * x t) (𝓝[<] 1) (𝓝 0) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (ε / 2) (by positivity)
  set C : ℝ := N * B with hC
  have hC0 : 0 ≤ C := by positivity
  have hS : ∀ n : ℕ, |∑ t ∈ range n, x t| ≤ ε / 2 * n + C := by
    intro n
    by_cases hn : N ≤ n
    · have h := hN n hn
      rw [Real.dist_eq, sub_zero] at h
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp; positivity
      · have hnpos : (0 : ℝ) < n := by exact_mod_cast h0
        rw [abs_mul, abs_inv, abs_of_pos hnpos, inv_mul_lt_iff₀ hnpos] at h
        nlinarith
    · push Not at hn
      have h1 := S_abs_le x B hB n
      have : (n : ℝ) * B ≤ N * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hB0
      have : 0 ≤ ε / 2 * n := by positivity
      linarith
  set a : ℝ := max 0 (1 - ε / (2 * (C + 1))) with ha
  have ha1 : a < 1 := by
    rw [ha, max_lt_iff]; constructor
    · norm_num
    · have : 0 < ε / (2 * (C + 1)) := by positivity
      linarith
  filter_upwards [Ioo_mem_nhdsLT ha1] with δ hδ
  have h0 : 0 ≤ δ := le_trans (le_max_left _ _) hδ.1.le
  have hq := quant x (ε / 2) C (by positivity) hS δ h0 hδ.2
  rw [Real.dist_eq, sub_zero]
  have hlt : 1 - δ < ε / (2 * (C + 1)) := by
    have := lt_of_le_of_lt (le_max_right _ _) hδ.1
    linarith
  have : (1 - δ) * C < ε / 2 := by
    have hC1 : 0 < C + 1 := by linarith
    calc (1 - δ) * C ≤ (1 - δ) * (C + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith [hδ.2])
      _ < ε / (2 * (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hlt hC1
      _ = ε / 2 := by field_simp
  linarith

/-- No exit: normalized discounted payoffs converge to the long-run average payoff. -/
theorem main (v : ℕ → ℝ) (B L : ℝ) (hB : ∀ t, |v t| ≤ B)
    (hc : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ range n, v t) atTop (𝓝 L)) :
    Tendsto (fun δ : ℝ => (1 - δ) * ∑' t, δ ^ t * v t) (𝓝[<] 1) (𝓝 L) := by
  set x : ℕ → ℝ := fun t => v t - L with hx
  have hxB : ∀ t, |x t| ≤ B + |L| := fun t =>
    le_trans (abs_sub _ _) (by linarith [hB t])
  have hxc : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ range n, x t) atTop (𝓝 0) := by
    have h := hc.sub_const L
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp only [hx, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have h0 := abel_zero x (B + |L|) hxB hxc
  have h1 := h0.add_const L
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
  have hδ0 : 0 ≤ δ := hδ.1.le
  have hgeo := hasSum_geometric_of_lt_one hδ0 hδ.2
  have hsx : Summable (fun t : ℕ => δ ^ t * x t) := by
    refine Summable.of_norm_bounded ((hgeo.mul_left (B + |L|)).summable) (fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 t)]
    nlinarith [hxB t, pow_nonneg hδ0 t]
  have hsum : HasSum (fun t : ℕ => δ ^ t * v t)
      (∑' t, δ ^ t * x t + L * (1 - δ)⁻¹) := by
    have h := hsx.hasSum.add (hgeo.mul_left L)
    have e : (fun t : ℕ => δ ^ t * v t) = fun t : ℕ => δ ^ t * x t + L * δ ^ t := by
      funext t; simp only [hx]; ring
    rw [e]; exact h
  rw [hsum.tsum_eq]
  have : (1 - δ) ≠ 0 := by linarith [hδ.2]
  field_simp

end ReputationExit.ABLAux


open Filter Topology in
theorem solution (v : ℕ → ℝ) (B L : ℝ) (hB : ∀ t, |v t| ≤ B)
    (hc : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, v t) atTop (𝓝 L)) :
    Tendsto (fun δ : ℝ => (1 - δ) * ∑' t, δ ^ t * v t) (𝓝[<] 1) (𝓝 L) :=
  ReputationExit.ABLAux.main v B L hB hc
