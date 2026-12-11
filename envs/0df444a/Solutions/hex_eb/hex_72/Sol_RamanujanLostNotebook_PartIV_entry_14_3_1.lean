-- Prove2me | solution 1 for RamanujanLostNotebook.PartIV.entry_14_3_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T01:28:11.34759+00:00
-- url     : https://prove2.me/submissions/0dca52bb-3d1b-427d-bb9a-fa460ea859a4

import Definitions.hex_f5.hex_e0.Def_RamanujanLostNotebook_PartIV_ch14_phiW

set_option autoImplicit false

open MeasureTheory RamanujanLostNotebook.PartIV

section Entry1431Helpers

/-! ### Step 1: Leibniz series `∑_{n=0}^{N-1} (-1)^n / (2n + 1) → π / 4` -/

private lemma integral_r_pow_even (n : ℕ) :
    (∫ r in (0 : ℝ)..1, r ^ (2 * n)) = 1 / (2 * (n : ℝ) + 1) := by
  have hd_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => u ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) (r ^ (2 * n)) r := by
    intro r _
    refine ((hasDerivAt_pow (2 * n + 1) r).div_const (2 * (n : ℝ) + 1)).congr_deriv ?_
    push_cast
    field_simp [hd_pos.ne']
  have hint : IntervalIntegrable (fun r : ℝ => r ^ (2 * n)) volume 0 1 :=
    (continuous_pow (2 * n)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

private lemma alt_geom_sq_sum (r : ℝ) (N : ℕ) :
    (1 + r ^ 2) * (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * r ^ (2 * n)) =
      1 - (-1 : ℝ) ^ N * r ^ (2 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, pow_succ (-1 : ℝ) N, pow_add r (2 * N) 2]
    ring

private lemma leibniz_series_tendsto :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1))
      Filter.atTop (nhds (Real.pi / 4)) := by
  have h_atan : (∫ r in (0 : ℝ)..1, 1 / (1 + r ^ 2)) = Real.pi / 4 := by
    have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Real.arctan (1 / (1 + r ^ 2)) r :=
      fun r _ => Real.hasDerivAt_arctan r
    have hc : Continuous (fun r : ℝ => 1 / (1 + r ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_pow 2)) (fun r => by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
    rw [Real.arctan_one, Real.arctan_zero, sub_zero]
  have h_id : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)) =
        Real.pi / 4 - ∫ r in (0 : ℝ)..1, (-1 : ℝ) ^ N * r ^ (2 * N) / (1 + r ^ 2) := by
    intro N
    have h_sum_int : (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)) =
        ∫ r in (0 : ℝ)..1, ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * r ^ (2 * n) := by
      clear h_atan
      induction N with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        have hi1 : IntervalIntegrable
            (fun r : ℝ => ∑ n ∈ Finset.range m, (-1 : ℝ) ^ n * r ^ (2 * n)) volume 0 1 :=
          (continuous_finsetSum (Finset.range m)
            (fun n _ => continuous_const.mul (continuous_pow (2 * n)))).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable
            (fun r : ℝ => (-1 : ℝ) ^ m * r ^ (2 * m)) volume 0 1 :=
          (continuous_const.mul (continuous_pow (2 * m))).intervalIntegrable 0 1
        have hfun : (fun r : ℝ => ∑ n ∈ Finset.range (m + 1), (-1 : ℝ) ^ n * r ^ (2 * n)) =
            (fun r : ℝ => (∑ n ∈ Finset.range m, (-1 : ℝ) ^ n * r ^ (2 * n)) +
              (-1 : ℝ) ^ m * r ^ (2 * m)) := by
          ext r; exact Finset.sum_range_succ _ m
        rw [hfun, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, integral_r_pow_even m]
        ring
    rw [h_sum_int, ← h_atan]
    have h1r2_ne : ∀ r : ℝ, 1 + r ^ 2 ≠ 0 := fun r => (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
    have hi_main : IntervalIntegrable (fun r : ℝ => 1 / (1 + r ^ 2)) volume 0 1 :=
      (continuous_const.div (continuous_const.add (continuous_pow 2)) h1r2_ne).intervalIntegrable 0 1
    have hi_rem : IntervalIntegrable
        (fun r : ℝ => (-1 : ℝ) ^ N * r ^ (2 * N) / (1 + r ^ 2)) volume 0 1 :=
      ((continuous_const.mul (continuous_pow (2 * N))).div
        (continuous_const.add (continuous_pow 2)) h1r2_ne).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hi_main hi_rem]
    refine intervalIntegral.integral_congr (fun r _ => ?_)
    have hden : 1 + r ^ 2 ≠ 0 := by positivity
    have halg := alt_geom_sq_sum r N
    rw [eq_sub_iff_add_eq]
    field_simp [hden]
    linarith
  have h_rem : Filter.Tendsto
      (fun N : ℕ => ∫ r in (0 : ℝ)..1, (-1 : ℝ) ^ N * r ^ (2 * N) / (1 + r ^ 2))
      Filter.atTop (nhds 0) := by
    have hub : Filter.Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have ht : Filter.Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 1
          (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
      exact ht.inv_tendsto_atTop.congr (fun _ => inv_eq_one_div _)
    refine squeeze_zero_norm (fun N => ?_) hub
    calc ‖∫ r in (0 : ℝ)..1, (-1 : ℝ) ^ N * r ^ (2 * N) / (1 + r ^ 2)‖
        ≤ ∫ r in (0 : ℝ)..1, r ^ (2 * N) := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
            ((continuous_pow (2 * N)).intervalIntegrable 0 1)
          filter_upwards with r hr
          rw [Set.mem_Ioc] at hr
          have hr0 : 0 ≤ r := hr.1.le
          rw [norm_div, norm_mul, Real.norm_eq_abs ((-1 : ℝ) ^ N), abs_pow, abs_neg, abs_one,
            one_pow, one_mul, Real.norm_of_nonneg (pow_nonneg hr0 (2 * N)),
            Real.norm_of_nonneg (by positivity : 0 ≤ 1 + r ^ 2)]
          exact div_le_self (pow_nonneg hr0 (2 * N)) (by nlinarith)
      _ = 1 / (2 * (N : ℝ) + 1) := integral_r_pow_even N
  have h_lim : Filter.Tendsto
      (fun N : ℕ => Real.pi / 4 - ∫ r in (0 : ℝ)..1, (-1 : ℝ) ^ N * r ^ (2 * N) / (1 + r ^ 2))
      Filter.atTop (nhds (Real.pi / 4)) := by
    simpa using (tendsto_const_nhds (x := Real.pi / 4)).sub h_rem
  exact h_lim.congr (fun N => (h_id N).symm)

/-! ### Step 2: Partial fraction sum for `1 / cosh(π x)` -/

private lemma trig_cos_odd_sum (u : ℝ) (N : ℕ) :
    2 * Real.sin u * (∑ n ∈ Finset.range N, Real.cos ((2 * (n : ℝ) + 1) * u)) =
      Real.sin (2 * (N : ℝ) * u) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    have hstep : 2 * Real.sin u * Real.cos ((2 * (N : ℝ) + 1) * u) =
        Real.sin (2 * ((N : ℝ) + 1) * u) - Real.sin (2 * (N : ℝ) * u) := by
      have ha : 2 * ((N : ℝ) + 1) * u = (2 * (N : ℝ) + 1) * u + u := by ring
      have hb : 2 * (N : ℝ) * u = (2 * (N : ℝ) + 1) * u - u := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma sin_odd_pi_div_two (n : ℕ) :
    Real.sin ((2 * (n : ℝ) + 1) * (Real.pi / 2)) = (-1 : ℝ) ^ n := by
  have h : (2 * (n : ℝ) + 1) * (Real.pi / 2) = (n : ℝ) * Real.pi + Real.pi / 2 := by ring
  rw [h, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

private lemma cos_odd_pi_div_two (n : ℕ) :
    Real.cos ((2 * (n : ℝ) + 1) * (Real.pi / 2)) = 0 := by
  have h : (2 * (n : ℝ) + 1) * (Real.pi / 2) = (n : ℝ) * Real.pi + Real.pi / 2 := by ring
  rw [h, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

private lemma integral_cos_odd (n : ℕ) :
    (∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos ((2 * (n : ℝ) + 1) * u)) =
      (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) := by
  set m : ℝ := 2 * (n : ℝ) + 1
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun y : ℝ => Real.sin (m * y) / m) (Real.cos (m * u)) u := by
    intro u _
    have h1 := ((hasDerivAt_id' u).const_mul m).sin
    have h2 := h1.div_const m
    refine h2.congr_deriv ?_
    field_simp [hm_pos.ne']
  have hint : IntervalIntegrable (fun u : ℝ => Real.cos (m * u)) volume 0 (Real.pi / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp [m]
  simp [sin_odd_pi_div_two]

private lemma integral_cosh_mul_cos_odd (x : ℝ) (n : ℕ) :
    (∫ u in (0 : ℝ)..(Real.pi / 2),
      Real.cosh (2 * x * u) * Real.cos ((2 * (n : ℝ) + 1) * u)) =
      Real.cosh (Real.pi * x) * ((-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) /
        ((2 * (n : ℝ) + 1) ^ 2 + 4 * x ^ 2)) := by
  set m : ℝ := 2 * (n : ℝ) + 1
  set α : ℝ := 2 * x
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hden_pos : 0 < m ^ 2 + α ^ 2 := by positivity
  let A : ℝ → ℝ := fun u =>
    (α * Real.sinh (α * u) * Real.cos (m * u) + m * Real.cosh (α * u) * Real.sin (m * u)) /
      (m ^ 2 + α ^ 2)
  have hdA : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt A (Real.cosh (α * u) * Real.cos (m * u)) u := by
    intro u _
    have h_sh : HasDerivAt (fun y : ℝ => Real.sinh (α * y)) (α * Real.cosh (α * u)) u := by
      have h := (Real.hasDerivAt_sinh (α * u)).comp u ((hasDerivAt_id' u).const_mul α)
      exact h.congr_deriv (by ring)
    have h_ch : HasDerivAt (fun y : ℝ => Real.cosh (α * y)) (α * Real.sinh (α * u)) u := by
      have h := (Real.hasDerivAt_cosh (α * u)).comp u ((hasDerivAt_id' u).const_mul α)
      exact h.congr_deriv (by ring)
    have h_cs : HasDerivAt (fun y : ℝ => Real.cos (m * y)) (-(m * Real.sin (m * u))) u := by
      have h := (Real.hasDerivAt_cos (m * u)).comp u ((hasDerivAt_id' u).const_mul m)
      exact h.congr_deriv (by ring)
    have h_sn : HasDerivAt (fun y : ℝ => Real.sin (m * y)) (m * Real.cos (m * u)) u := by
      have h := (Real.hasDerivAt_sin (m * u)).comp u ((hasDerivAt_id' u).const_mul m)
      exact h.congr_deriv (by ring)
    have h1 := (h_sh.const_mul α).mul h_cs
    have h2 := (h_ch.const_mul m).mul h_sn
    have h_num := (h1.add h2).div_const (m ^ 2 + α ^ 2)
    refine h_num.congr_deriv ?_
    field_simp [hden_pos.ne']
    ring
  have hint : IntervalIntegrable
      (fun u : ℝ => Real.cosh (α * u) * Real.cos (m * u)) volume 0 (Real.pi / 2) :=
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdA hint]
  dsimp [A, m, α]
  have hpi : 2 * x * (Real.pi / 2) = Real.pi * x := by ring
  rw [hpi, cos_odd_pi_div_two n, sin_odd_pi_div_two n]
  simp only [mul_zero, zero_mul, Real.sinh_zero, Real.sin_zero, add_zero, zero_add, zero_div,
    sub_zero]
  have hden2 : (2 * (n : ℝ) + 1) ^ 2 + (2 * x) ^ 2 = (2 * (n : ℝ) + 1) ^ 2 + 4 * x ^ 2 := by ring
  rw [hden2]
  ring

private noncomputable def phiCosh (x u : ℝ) : ℝ :=
  if u = 0 then 0 else (Real.cosh (2 * x * u) - 1) / (2 * Real.sin u)

private lemma continuousOn_phiCosh (x : ℝ) :
    ContinuousOn (phiCosh x) (Set.Icc 0 (Real.pi / 2)) := by
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0
    refine ContinuousAt.continuousWithinAt ?_
    rw [continuousAt_iff_punctured_nhds]
    have hd_ch : HasDerivAt (fun y : ℝ => Real.cosh (2 * x * y)) 0 0 := by
      have h := (Real.hasDerivAt_cosh (2 * x * 0)).comp (0 : ℝ)
        ((hasDerivAt_id' 0).const_mul (2 * x))
      refine h.congr_deriv ?_
      simp
    have hsl_ch : Filter.Tendsto (fun y : ℝ => (Real.cosh (2 * x * y) - 1) / y)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have h := hd_ch.tendsto_slope_zero
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y _
      simp [smul_eq_mul, inv_mul_eq_div]
    have hsl_sin : Filter.Tendsto (fun y : ℝ => Real.sin y / y)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      rw [Real.cos_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y _
      simp [Real.sin_zero, smul_eq_mul, inv_mul_eq_div]
    have hcomb := (hsl_ch.div ((tendsto_const_nhds (x := (2 : ℝ))).mul hsl_sin)
      (by norm_num : (2 : ℝ) * 1 ≠ 0))
    have hzero : (0 : ℝ) / (2 * 1) = phiCosh x 0 := by dsimp [phiCosh]; norm_num
    rw [hzero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy_ne : y ≠ 0 := hy
    dsimp [phiCosh]
    rw [if_neg hy_ne]
    by_cases hsy : Real.sin y = 0
    · simp [hsy]
    · field_simp [hy_ne, hsy]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hsin_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [hu.2, Real.pi_pos])
    have hc : ContinuousAt (fun y : ℝ => (Real.cosh (2 * x * y) - 1) / (2 * Real.sin y)) u :=
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub
        continuous_const).continuousAt.div
        (continuous_const.mul Real.continuous_sin).continuousAt (by positivity)
    have hc' : ContinuousAt (phiCosh x) u := by
      refine hc.congr ?_
      filter_upwards [eventually_ne_nhds hu0] with y hy
      simp [phiCosh, hy]
    exact hc'.continuousWithinAt

private lemma riemann_lebesgue_phiCosh (x : ℝ) :
    Filter.Tendsto
      (fun N : ℕ => ∫ u in (0 : ℝ)..(Real.pi / 2), phiCosh x u * Real.sin (2 * (N : ℝ) * u))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  have hcont := continuousOn_phiCosh x
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hM_nn : 0 ≤ M := by
    have h0 := hM 0 ⟨le_rfl, hpi2_pos.le⟩
    exact le_trans (norm_nonneg _) h0
  set M1 : ℝ := M + 1
  have hM1_pos : 0 < M1 := by dsimp [M1]; linarith
  set δ : ℝ := min (Real.pi / 4) (ε / (4 * M1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt : δ < Real.pi / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have hδ_le_eps : M1 * δ ≤ ε / 4 := by
    have h : δ ≤ ε / (4 * M1) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h hM1_pos.le
    have h3 : M1 * (ε / (4 * M1)) = ε / 4 := by field_simp [hM1_pos.ne']
    linarith
  let phi' : ℝ → ℝ := fun u =>
    ((2 * x * Real.sinh (2 * x * u)) * (2 * Real.sin u) -
      (Real.cosh (2 * x * u) - 1) * (2 * Real.cos u)) / (2 * Real.sin u) ^ 2
  have hphi'_cont : ContinuousOn phi' (Set.Icc δ (Real.pi / 2)) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hδ_pos hu.1
    have hsin_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [hu.2, Real.pi_pos])
    have hnum_c : Continuous (fun y : ℝ =>
        (2 * x * Real.sinh (2 * x * y)) * (2 * Real.sin y) -
          (Real.cosh (2 * x * y) - 1) * (2 * Real.cos y)) :=
      ((continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).mul
        (continuous_const.mul Real.continuous_sin)).sub
        (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const).mul
          (continuous_const.mul Real.continuous_cos))
    have hden_c : Continuous (fun y : ℝ => (2 * Real.sin y) ^ 2) :=
      (continuous_const.mul Real.continuous_sin).pow 2
    exact (hnum_c.continuousAt.div hden_c.continuousAt (by positivity)).continuousWithinAt
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hphi'_cont
  have hM'_nn : 0 ≤ M' :=
    le_trans (norm_nonneg _) (hM' δ ⟨le_rfl, hδ_lt.le⟩)
  have hd_phi : ∀ u ∈ Set.Icc δ (Real.pi / 2), HasDerivAt (phiCosh x) (phi' u) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hδ_pos hu.1
    have hsin_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [hu.2, Real.pi_pos])
    have hd1 : HasDerivAt (fun y : ℝ => Real.cosh (2 * x * y) - 1)
        (2 * x * Real.sinh (2 * x * u)) u := by
      have h := ((Real.hasDerivAt_cosh (2 * x * u)).comp u
        ((hasDerivAt_id' u).const_mul (2 * x))).sub_const 1
      exact h.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ => 2 * Real.sin y) (2 * Real.cos u) u := by
      simpa using (Real.hasDerivAt_sin u).const_mul 2
    have hdq := hd1.div hd2 (by positivity)
    exact hdq.congr_of_eventuallyEq (by
      filter_upwards [eventually_ne_nhds hu_pos.ne'] with y hy
      simp [phiCosh, hy])
  set C : ℝ := 2 * M1 + M' * (Real.pi / 2 - δ)
  have hC_pos : 0 < C := by
    dsimp [C]
    have : 0 ≤ M' * (Real.pi / 2 - δ) := mul_nonneg hM'_nn (by linarith)
    linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN_ge_N0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN_ge_1)
  rw [Real.dist_eq, sub_zero]
  have hf_cont : ContinuousOn
      (fun u : ℝ => phiCosh x u * Real.sin (2 * (N : ℝ) * u)) (Set.Icc 0 (Real.pi / 2)) :=
    hcont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hi1 : IntervalIntegrable
      (fun u : ℝ => phiCosh x u * Real.sin (2 * (N : ℝ) * u)) volume 0 δ :=
    (hf_cont.mono (Set.Icc_subset_Icc le_rfl hδ_lt.le)).intervalIntegrable_of_Icc hδ_pos.le
  have hi2 : IntervalIntegrable
      (fun u : ℝ => phiCosh x u * Real.sin (2 * (N : ℝ) * u)) volume δ (Real.pi / 2) :=
    (hf_cont.mono (Set.Icc_subset_Icc hδ_pos.le le_rfl)).intervalIntegrable_of_Icc hδ_lt.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hb1 : |∫ u in (0 : ℝ)..δ, phiCosh x u * Real.sin (2 * (N : ℝ) * u)| ≤ ε / 4 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := M1)
      (f := fun u : ℝ => phiCosh x u * Real.sin (2 * (N : ℝ) * u)) (a := 0) (b := δ) (by
        intro u hu
        rw [Set.uIoc_of_le hδ_pos.le] at hu
        have hu_mem : u ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hu.1.le, le_trans hu.2 hδ_lt.le⟩
        have h1 := hM u hu_mem
        have h2 : ‖Real.sin (2 * (N : ℝ) * u)‖ ≤ 1 := by
          rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
        rw [norm_mul]
        calc ‖phiCosh x u‖ * ‖Real.sin (2 * (N : ℝ) * u)‖
            ≤ M * 1 := mul_le_mul h1 h2 (norm_nonneg _) hM_nn
          _ ≤ M1 := by dsimp [M1]; linarith)
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hδ_pos), sub_zero] at hnorm
    linarith
  have hb2 : |∫ u in δ..(Real.pi / 2), phiCosh x u * Real.sin (2 * (N : ℝ) * u)| < ε / 2 := by
    set ω : ℝ := 2 * (N : ℝ)
    have hω_pos : 0 < ω := by dsimp [ω]; positivity
    let B : ℝ → ℝ := fun u => -(phiCosh x u * Real.cos (ω * u) / ω)
    have hdB : ∀ u ∈ Set.uIcc δ (Real.pi / 2),
        HasDerivAt B (phiCosh x u * Real.sin (ω * u) - phi' u * Real.cos (ω * u) / ω) u := by
      intro u hu
      rw [Set.uIcc_of_le hδ_lt.le] at hu
      have hd_c : HasDerivAt (fun y : ℝ => Real.cos (ω * y)) (-(ω * Real.sin (ω * u))) u := by
        have h := (Real.hasDerivAt_cos (ω * u)).comp u ((hasDerivAt_id' u).const_mul ω)
        exact h.congr_deriv (by ring)
      have hprod := (((hd_phi u hu).mul hd_c).div_const ω).neg
      refine hprod.congr_deriv ?_
      field_simp [hω_pos.ne']
      ring
    have hi_rem : IntervalIntegrable
        (fun u : ℝ => phi' u * Real.cos (ω * u) / ω) volume δ (Real.pi / 2) :=
      ((hphi'_cont.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).div_const
        ω).intervalIntegrable_of_Icc hδ_lt.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdB (hi2.sub hi_rem)
    rw [intervalIntegral.integral_sub hi2 hi_rem] at hftc
    have hibp : (∫ u in δ..(Real.pi / 2), phiCosh x u * Real.sin (ω * u)) =
        (B (Real.pi / 2) - B δ) + ∫ u in δ..(Real.pi / 2), phi' u * Real.cos (ω * u) / ω := by
      linarith
    rw [hibp]
    have hB_hi : |B (Real.pi / 2)| ≤ M1 / ω := by
      dsimp [B]
      rw [abs_neg, abs_div, abs_of_pos hω_pos, abs_mul]
      have h1 : |phiCosh x (Real.pi / 2)| ≤ M := by
        simpa [Real.norm_eq_abs] using hM (Real.pi / 2) ⟨hpi2_pos.le, le_rfl⟩
      have h2 := Real.abs_cos_le_one (ω * (Real.pi / 2))
      have hprod : |phiCosh x (Real.pi / 2)| * |Real.cos (ω * (Real.pi / 2))| ≤ M1 := by
        calc |phiCosh x (Real.pi / 2)| * |Real.cos (ω * (Real.pi / 2))|
            ≤ M * 1 := mul_le_mul h1 h2 (abs_nonneg _) hM_nn
          _ ≤ M1 := by dsimp [M1]; linarith
      exact div_le_div_of_nonneg_right hprod hω_pos.le
    have hB_lo : |B δ| ≤ M1 / ω := by
      dsimp [B]
      rw [abs_neg, abs_div, abs_of_pos hω_pos, abs_mul]
      have h1 : |phiCosh x δ| ≤ M := by
        simpa [Real.norm_eq_abs] using hM δ ⟨hδ_pos.le, hδ_lt.le⟩
      have h2 := Real.abs_cos_le_one (ω * δ)
      have hprod : |phiCosh x δ| * |Real.cos (ω * δ)| ≤ M1 := by
        calc |phiCosh x δ| * |Real.cos (ω * δ)|
            ≤ M * 1 := mul_le_mul h1 h2 (abs_nonneg _) hM_nn
          _ ≤ M1 := by dsimp [M1]; linarith
      exact div_le_div_of_nonneg_right hprod hω_pos.le
    have h_int_rem : |∫ u in δ..(Real.pi / 2), phi' u * Real.cos (ω * u) / ω| ≤
        (M' / ω) * (Real.pi / 2 - δ) := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := M' / ω)
        (f := fun u : ℝ => phi' u * Real.cos (ω * u) / ω) (a := δ) (b := Real.pi / 2) (by
          intro u hu
          rw [Set.uIoc_of_le hδ_lt.le] at hu
          have h1 := hM' u ⟨hu.1.le, hu.2⟩
          have h2 : ‖Real.cos (ω * u)‖ ≤ 1 := by
            rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
          rw [norm_div, norm_mul, Real.norm_of_nonneg hω_pos.le]
          have hprod : ‖phi' u‖ * ‖Real.cos (ω * u)‖ ≤ M' := by
            calc ‖phi' u‖ * ‖Real.cos (ω * u)‖
                ≤ M' * 1 := mul_le_mul h1 h2 (norm_nonneg _) hM'_nn
              _ = M' := mul_one M'
          exact div_le_div_of_nonneg_right hprod hω_pos.le)
      rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hδ_lt)] at hn
    have htri1 := abs_add_le (B (Real.pi / 2) - B δ)
      (∫ u in δ..(Real.pi / 2), phi' u * Real.cos (ω * u) / ω)
    have htri2 := abs_sub (B (Real.pi / 2)) (B δ)
    have htot : |(B (Real.pi / 2) - B δ) +
        ∫ u in δ..(Real.pi / 2), phi' u * Real.cos (ω * u) / ω| ≤ C / ω := by
      have hrew : M1 / ω + M1 / ω + (M' / ω) * (Real.pi / 2 - δ) = C / ω := by
        dsimp [C]; ring
      linarith
    have hC_lt : C / ω < ε / 2 := by
      rw [div_lt_iff₀ hω_pos]
      have hN0_lt : C / (ε / 2) < (N : ℝ) :=
        lt_of_lt_of_le hN0 (by exact_mod_cast hN_ge_N0)
      have hhalf_pos : 0 < ε / 2 := by positivity
      have h1 : C < (N : ℝ) * (ε / 2) := (div_lt_iff₀ hhalf_pos).mp hN0_lt
      dsimp [ω]
      linarith
    linarith
  have htri := abs_add_le
    (∫ u in (0 : ℝ)..δ, phiCosh x u * Real.sin (2 * (N : ℝ) * u))
    (∫ u in δ..(Real.pi / 2), phiCosh x u * Real.sin (2 * (N : ℝ) * u))
  linarith

private lemma cosh_partial_fraction_tendsto (x : ℝ) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N,
        (4 / Real.pi) * ((-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) /
          ((2 * (n : ℝ) + 1) ^ 2 + 4 * x ^ 2)))
      Filter.atTop (nhds (1 / Real.cosh (Real.pi * x))) := by
  have h_id : ∀ N : ℕ,
      Real.cosh (Real.pi * x) *
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) /
          ((2 * (n : ℝ) + 1) ^ 2 + 4 * x ^ 2)) -
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), phiCosh x u * Real.sin (2 * (N : ℝ) * u) := by
    intro N
    have h_pt : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        (Real.cosh (2 * x * u) - 1) *
          (∑ n ∈ Finset.range N, Real.cos ((2 * (n : ℝ) + 1) * u)) =
        phiCosh x u * Real.sin (2 * (N : ℝ) * u) := by
      intro u hu
      rw [Set.uIcc_of_le (by positivity)] at hu
      by_cases hu0 : u = 0
      · subst hu0
        simp [phiCosh]
      · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        have hsin_pos : 0 < Real.sin u :=
          Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [hu.2, Real.pi_pos])
        dsimp [phiCosh]
        rw [if_neg hu0, ← trig_cos_odd_sum u N]
        field_simp [hsin_pos.ne']
    have h_int_congr : (∫ u in (0 : ℝ)..(Real.pi / 2),
        phiCosh x u * Real.sin (2 * (N : ℝ) * u)) =
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        (Real.cosh (2 * x * u) - 1) *
          (∑ n ∈ Finset.range N, Real.cos ((2 * (n : ℝ) + 1) * u)) :=
      (intervalIntegral.integral_congr h_pt).symm
    rw [h_int_congr]
    clear h_pt h_int_congr
    induction N with
    | zero => simp
    | succ m ihm =>
      have hfun : (fun u : ℝ => (Real.cosh (2 * x * u) - 1) *
          (∑ n ∈ Finset.range (m + 1), Real.cos ((2 * (n : ℝ) + 1) * u))) =
        (fun u : ℝ => (Real.cosh (2 * x * u) - 1) *
            (∑ n ∈ Finset.range m, Real.cos ((2 * (n : ℝ) + 1) * u)) +
          (Real.cosh (2 * x * u) * Real.cos ((2 * (m : ℝ) + 1) * u) -
            Real.cos ((2 * (m : ℝ) + 1) * u))) := by
        ext u
        rw [Finset.sum_range_succ]
        ring
      have hi_prev : IntervalIntegrable
          (fun u : ℝ => (Real.cosh (2 * x * u) - 1) *
            (∑ n ∈ Finset.range m, Real.cos ((2 * (n : ℝ) + 1) * u)))
          volume 0 (Real.pi / 2) :=
        (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub
          continuous_const).mul
          (continuous_finsetSum (Finset.range m) (fun n _ =>
            Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      have hi_ch : IntervalIntegrable
          (fun u : ℝ => Real.cosh (2 * x * u) * Real.cos ((2 * (m : ℝ) + 1) * u))
          volume 0 (Real.pi / 2) :=
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi_cs : IntervalIntegrable
          (fun u : ℝ => Real.cos ((2 * (m : ℝ) + 1) * u)) volume 0 (Real.pi / 2) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      rw [hfun, intervalIntegral.integral_add hi_prev (hi_ch.sub hi_cs),
        intervalIntegral.integral_sub hi_ch hi_cs,
        ← ihm, integral_cosh_mul_cos_odd x m, integral_cos_odd m,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have h_sum_raw : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) /
        ((2 * (n : ℝ) + 1) ^ 2 + 4 * x ^ 2))
      Filter.atTop (nhds ((Real.pi / 4) / Real.cosh (Real.pi * x))) := by
    have h_add := (riemann_lebesgue_phiCosh x).add leibniz_series_tendsto
    rw [zero_add] at h_add
    have h_ch_pos : 0 < Real.cosh (Real.pi * x) := Real.cosh_pos _
    have h_div := h_add.div_const (Real.cosh (Real.pi * x))
    refine h_div.congr (fun N => ?_)
    have hid := h_id N
    have hnum : (∫ u in (0 : ℝ)..(Real.pi / 2), phiCosh x u * Real.sin (2 * (N : ℝ) * u)) +
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)) =
      Real.cosh (Real.pi * x) *
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) /
          ((2 * (n : ℝ) + 1) ^ 2 + 4 * x ^ 2)) := by linarith
    rw [hnum, mul_div_cancel_left₀ _ h_ch_pos.ne']
  have h_scaled := h_sum_raw.const_mul (4 / Real.pi)
  have h_lim_eq : (4 / Real.pi) * ((Real.pi / 4) / Real.cosh (Real.pi * x)) =
      1 / Real.cosh (Real.pi * x) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne, (Real.cosh_pos (Real.pi * x)).ne']
  rw [h_lim_eq] at h_scaled
  exact h_scaled.congr (fun N => by rw [Finset.mul_sum])

/-! ### Step 3: Self-reciprocal cosine transform `∫_0^∞ 2 cos(2π x y) / cosh(π y) dy = 1 / cosh(π x)` -/

private lemma integrableOn_Ioi_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => Real.exp (-a * y)) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun y => -(Real.exp (-a * y) / a)
  have hcont : Continuous (fun y : ℝ => -(Real.exp (-a * y) / a)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const a).neg
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt g (Real.exp (-a * y)) y := by
    intro y _
    have h1 := ((Real.hasDerivAt_exp (-a * y)).comp y
      ((hasDerivAt_id' y).const_mul (-a))).div_const a
    refine h1.neg.congr_deriv ?_
    field_simp [ha.ne']
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ => -a * y) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) Filter.tendsto_id
    have h2 : Filter.Tendsto (fun y : ℝ => Real.exp (-a * y)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa [g] using (h2.div_const a).neg
  exact integrableOn_Ioi_deriv_of_nonneg hcont.continuousAt.continuousWithinAt hderiv
    (fun y _ => (Real.exp_pos _).le) hg_lim

private lemma integral_Ioi_exp_neg_mul_cos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ y in Set.Ioi (0 : ℝ), Real.exp (-a * y) * Real.cos (b * y)) =
      a / (a ^ 2 + b ^ 2) := by
  have hden_pos : 0 < a ^ 2 + b ^ 2 := by positivity
  let F : ℝ → ℝ := fun y =>
    Real.exp (-a * y) * (-a * Real.cos (b * y) + b * Real.sin (b * y)) / (a ^ 2 + b ^ 2)
  have hdF : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-a * y) * Real.cos (b * y)) y := by
    intro y _
    have he : HasDerivAt (fun u : ℝ => Real.exp (-a * u)) (-a * Real.exp (-a * y)) y := by
      have h := (Real.hasDerivAt_exp (-a * y)).comp y ((hasDerivAt_id' y).const_mul (-a))
      exact h.congr_deriv (by ring)
    have hc : HasDerivAt (fun u : ℝ => Real.cos (b * u)) (-(b * Real.sin (b * y))) y := by
      have h := (Real.hasDerivAt_cos (b * y)).comp y ((hasDerivAt_id' y).const_mul b)
      exact h.congr_deriv (by ring)
    have hs : HasDerivAt (fun u : ℝ => Real.sin (b * u)) (b * Real.cos (b * y)) y := by
      have h := (Real.hasDerivAt_sin (b * y)).comp y ((hasDerivAt_id' y).const_mul b)
      exact h.congr_deriv (by ring)
    have htrig := (hc.const_mul (-a)).add (hs.const_mul b)
    have hprod := (he.mul htrig).div_const (a ^ 2 + b ^ 2)
    refine hprod.congr_deriv ?_
    dsimp
    field_simp [hden_pos.ne']
    ring
  have hint : IntegrableOn (fun y : ℝ => Real.exp (-a * y) * Real.cos (b * y)) (Set.Ioi 0) := by
    refine (integrableOn_Ioi_exp_neg ha).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · filter_upwards with y
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hlim : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ => -a * y) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) Filter.tendsto_id
    have he_lim : Filter.Tendsto (fun y : ℝ => Real.exp (-a * y)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    have h_ub : Filter.Tendsto
        (fun y : ℝ => ((|a| + |b|) / (a ^ 2 + b ^ 2)) * Real.exp (-a * y))
        Filter.atTop (nhds 0) := by
      simpa using he_lim.const_mul ((|a| + |b|) / (a ^ 2 + b ^ 2))
    refine squeeze_zero_norm (fun y => ?_) h_ub
    dsimp [F]
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden_pos]
    have ht1 := abs_add_le (-a * Real.cos (b * y)) (b * Real.sin (b * y))
    have hc1 : |-a * Real.cos (b * y)| ≤ |a| := by
      rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one _)
    have hs1 : |b * Real.sin (b * y)| ≤ |b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_sin_le_one _)
    have hnum : |-a * Real.cos (b * y) + b * Real.sin (b * y)| ≤ |a| + |b| := by linarith
    have hmul := mul_le_mul_of_nonneg_left hnum (Real.exp_pos (-a * y)).le
    calc Real.exp (-a * y) * |-a * Real.cos (b * y) + b * Real.sin (b * y)| / (a ^ 2 + b ^ 2)
        ≤ Real.exp (-a * y) * (|a| + |b|) / (a ^ 2 + b ^ 2) :=
          div_le_div_of_nonneg_right hmul hden_pos.le
      _ = ((|a| + |b|) / (a ^ 2 + b ^ 2)) * Real.exp (-a * y) := by ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hdF hint hlim]
  dsimp [F]
  simp
  ring

private lemma fourier_cosine_sech_real (x : ℝ) :
    (∫ y in Set.Ioi (0 : ℝ), 2 * Real.cos (2 * Real.pi * x * y) / Real.cosh (Real.pi * y)) =
      1 / Real.cosh (Real.pi * x) := by
  let GN : ℕ → ℝ → ℝ := fun N y =>
    ∑ n ∈ Finset.range N,
      4 * (-1 : ℝ) ^ n *
        (Real.exp (-((2 * (n : ℝ) + 1) * Real.pi) * y) * Real.cos (2 * Real.pi * x * y))
  have hGN_closed : ∀ (N : ℕ) (y : ℝ),
      GN N y =
        4 * Real.exp (-Real.pi * y) * (1 - (-Real.exp (-2 * Real.pi * y)) ^ N) /
          (1 + Real.exp (-2 * Real.pi * y)) * Real.cos (2 * Real.pi * x * y) := by
    intro N y
    have hgeom : (1 + Real.exp (-2 * Real.pi * y)) *
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * Real.exp (-2 * Real.pi * y) ^ n) =
        1 - (-Real.exp (-2 * Real.pi * y)) ^ N := by
      induction N with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, mul_add, ihm, pow_succ (-Real.exp (-2 * Real.pi * y)) m]
        have hneg : (-Real.exp (-2 * Real.pi * y)) ^ m =
            (-1 : ℝ) ^ m * Real.exp (-2 * Real.pi * y) ^ m := by
          rw [← mul_pow]; ring_nf
        rw [hneg]
        ring
    have hden_pos : 0 < 1 + Real.exp (-2 * Real.pi * y) := by positivity
    have hterm : ∀ n : ℕ,
        Real.exp (-((2 * (n : ℝ) + 1) * Real.pi) * y) =
          Real.exp (-Real.pi * y) * Real.exp (-2 * Real.pi * y) ^ n := by
      intro n
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    dsimp [GN]
    have hpull : (∑ n ∈ Finset.range N,
        4 * (-1 : ℝ) ^ n *
          (Real.exp (-((2 * (n : ℝ) + 1) * Real.pi) * y) * Real.cos (2 * Real.pi * x * y))) =
      4 * Real.exp (-Real.pi * y) * Real.cos (2 * Real.pi * x * y) *
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * Real.exp (-2 * Real.pi * y) ^ n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [hterm n]
      ring
    have hsum_eq : (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * Real.exp (-2 * Real.pi * y) ^ n) =
        (1 - (-Real.exp (-2 * Real.pi * y)) ^ N) / (1 + Real.exp (-2 * Real.pi * y)) := by
      rw [eq_div_iff hden_pos.ne']
      linarith [hgeom]
    rw [hpull, hsum_eq]
    ring
  have hGN_meas : ∀ N : ℕ,
      AEStronglyMeasurable (GN N) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro N
    refine Continuous.aestronglyMeasurable ?_
    exact continuous_finsetSum (Finset.range N) (fun n _ =>
      continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  have hbound_int : Integrable (fun y : ℝ => 8 * Real.exp (-Real.pi * y))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_Ioi_exp_neg Real.pi_pos).const_mul 8
  have hGN_bound : ∀ N : ℕ, ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖GN N y‖ ≤ 8 * Real.exp (-Real.pi * y) := by
    intro N
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with y hy
    rw [Set.mem_Ioi] at hy
    rw [hGN_closed N y, Real.norm_eq_abs, abs_mul, abs_div]
    have he_pos : 0 < Real.exp (-Real.pi * y) := Real.exp_pos _
    have hden_ge1 : 1 ≤ 1 + Real.exp (-2 * Real.pi * y) := by
      linarith [Real.exp_pos (-2 * Real.pi * y)]
    rw [abs_of_pos (by linarith : 0 < 1 + Real.exp (-2 * Real.pi * y))]
    have he2_lt1 : Real.exp (-2 * Real.pi * y) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    have hpow_le1 : |(-Real.exp (-2 * Real.pi * y)) ^ N| ≤ 1 := by
      rw [abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact pow_le_one₀ (Real.exp_pos _).le he2_lt1.le
    have h1_sub_le2 : |1 - (-Real.exp (-2 * Real.pi * y)) ^ N| ≤ 2 := by
      have ht := abs_sub (1 : ℝ) ((-Real.exp (-2 * Real.pi * y)) ^ N)
      rw [abs_one] at ht
      linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.exp (-Real.pi * y))]
    have hnum_le : 4 * Real.exp (-Real.pi * y) * |1 - (-Real.exp (-2 * Real.pi * y)) ^ N| ≤
        8 * Real.exp (-Real.pi * y) := by nlinarith
    have hquot_le : 4 * Real.exp (-Real.pi * y) * |1 - (-Real.exp (-2 * Real.pi * y)) ^ N| /
        (1 + Real.exp (-2 * Real.pi * y)) ≤ 8 * Real.exp (-Real.pi * y) := by
      calc 4 * Real.exp (-Real.pi * y) * |1 - (-Real.exp (-2 * Real.pi * y)) ^ N| /
            (1 + Real.exp (-2 * Real.pi * y))
          ≤ (8 * Real.exp (-Real.pi * y)) / 1 :=
            div_le_div₀ (by positivity) hnum_le zero_lt_one hden_ge1
        _ = 8 * Real.exp (-Real.pi * y) := div_one _
    calc (4 * Real.exp (-Real.pi * y) * |1 - (-Real.exp (-2 * Real.pi * y)) ^ N| /
          (1 + Real.exp (-2 * Real.pi * y))) * |Real.cos (2 * Real.pi * x * y)|
        ≤ (8 * Real.exp (-Real.pi * y)) * 1 :=
          mul_le_mul hquot_le (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = 8 * Real.exp (-Real.pi * y) := mul_one _
  have hGN_lim : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Filter.Tendsto (fun N : ℕ => GN N y) Filter.atTop
        (nhds (2 * Real.cos (2 * Real.pi * x * y) / Real.cosh (Real.pi * y))) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with y hy
    rw [Set.mem_Ioi] at hy
    have he2_lt1 : |-Real.exp (-2 * Real.pi * y)| < 1 := by
      rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    have hpow0 : Filter.Tendsto (fun N : ℕ => (-Real.exp (-2 * Real.pi * y)) ^ N)
        Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one he2_lt1
    have hclosed_lim : Filter.Tendsto
        (fun N : ℕ => 4 * Real.exp (-Real.pi * y) * (1 - (-Real.exp (-2 * Real.pi * y)) ^ N) /
          (1 + Real.exp (-2 * Real.pi * y)) * Real.cos (2 * Real.pi * x * y))
        Filter.atTop
        (nhds (4 * Real.exp (-Real.pi * y) * (1 - 0) /
          (1 + Real.exp (-2 * Real.pi * y)) * Real.cos (2 * Real.pi * x * y))) :=
      (((tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow0)).div_const _).mul_const _)
    have hcosh_eq : 4 * Real.exp (-Real.pi * y) * (1 - 0) /
        (1 + Real.exp (-2 * Real.pi * y)) * Real.cos (2 * Real.pi * x * y) =
        2 * Real.cos (2 * Real.pi * x * y) / Real.cosh (Real.pi * y) := by
      rw [Real.cosh_eq]
      have he_pos : 0 < Real.exp (Real.pi * y) := Real.exp_pos _
      have he1 : Real.exp (-Real.pi * y) = (Real.exp (Real.pi * y))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have he2 : Real.exp (-2 * Real.pi * y) = ((Real.exp (Real.pi * y)) ^ 2)⁻¹ := by
        rw [← inv_pow, ← he1, ← Real.exp_nat_mul]; congr 1; ring
      rw [show -(Real.pi * y) = -Real.pi * y by ring, he1, he2]
      have hden1 : 1 + ((Real.exp (Real.pi * y)) ^ 2)⁻¹ ≠ 0 := by positivity
      have hden2 : Real.exp (Real.pi * y) + (Real.exp (Real.pi * y))⁻¹ ≠ 0 := by positivity
      field_simp [he_pos.ne', hden1, hden2]
      ring
    rw [hcosh_eq] at hclosed_lim
    exact hclosed_lim.congr (fun N => (hGN_closed N y).symm)
  have hDCT : Filter.Tendsto
      (fun N : ℕ => ∫ y in Set.Ioi (0 : ℝ), GN N y)
      Filter.atTop
      (nhds (∫ y in Set.Ioi (0 : ℝ),
        2 * Real.cos (2 * Real.pi * x * y) / Real.cosh (Real.pi * y))) :=
    tendsto_integral_of_dominated_convergence (fun y : ℝ => 8 * Real.exp (-Real.pi * y))
      hGN_meas hbound_int hGN_bound hGN_lim
  have hGN_int : ∀ N : ℕ,
      (∫ y in Set.Ioi (0 : ℝ), GN N y) =
        ∑ n ∈ Finset.range N,
          (4 / Real.pi) * ((-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) /
            ((2 * (n : ℝ) + 1) ^ 2 + 4 * x ^ 2)) := by
    intro N
    dsimp [GN]
    induction N with
    | zero => simp
    | succ m ihm =>
      have hfun : (fun y : ℝ => ∑ n ∈ Finset.range (m + 1),
          4 * (-1 : ℝ) ^ n *
            (Real.exp (-((2 * (n : ℝ) + 1) * Real.pi) * y) * Real.cos (2 * Real.pi * x * y))) =
        (fun y : ℝ => (∑ n ∈ Finset.range m,
            4 * (-1 : ℝ) ^ n *
              (Real.exp (-((2 * (n : ℝ) + 1) * Real.pi) * y) * Real.cos (2 * Real.pi * x * y))) +
          4 * (-1 : ℝ) ^ m *
            (Real.exp (-((2 * (m : ℝ) + 1) * Real.pi) * y) * Real.cos (2 * Real.pi * x * y))) := by
        ext y; exact Finset.sum_range_succ _ m
      have hterm_int : ∀ n : ℕ, IntegrableOn
          (fun y : ℝ => 4 * (-1 : ℝ) ^ n *
            (Real.exp (-((2 * (n : ℝ) + 1) * Real.pi) * y) * Real.cos (2 * Real.pi * x * y)))
          (Set.Ioi 0) := by
        intro n
        have ha_pos : 0 < (2 * (n : ℝ) + 1) * Real.pi := by positivity
        refine ((integrableOn_Ioi_exp_neg ha_pos).mono' ?_ ?_).const_mul (4 * (-1 : ℝ) ^ n)
        · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        · filter_upwards with y
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      have hsum_int : IntegrableOn
          (fun y : ℝ => ∑ n ∈ Finset.range m,
            4 * (-1 : ℝ) ^ n *
              (Real.exp (-((2 * (n : ℝ) + 1) * Real.pi) * y) * Real.cos (2 * Real.pi * x * y)))
          (Set.Ioi 0) := by
        clear ihm hfun
        induction m with
        | zero => simp
        | succ k ihk =>
          have hfk : (fun y : ℝ => ∑ n ∈ Finset.range (k + 1),
              4 * (-1 : ℝ) ^ n *
                (Real.exp (-((2 * (n : ℝ) + 1) * Real.pi) * y) * Real.cos (2 * Real.pi * x * y))) =
            (fun y : ℝ => (∑ n ∈ Finset.range k,
                4 * (-1 : ℝ) ^ n *
                  (Real.exp (-((2 * (n : ℝ) + 1) * Real.pi) * y) * Real.cos (2 * Real.pi * x * y))) +
              4 * (-1 : ℝ) ^ k *
                (Real.exp (-((2 * (k : ℝ) + 1) * Real.pi) * y) * Real.cos (2 * Real.pi * x * y))) := by
            ext y; exact Finset.sum_range_succ _ k
          rw [hfk]
          exact ihk.add (hterm_int k)
      rw [hfun, MeasureTheory.integral_add hsum_int (hterm_int m), ihm,
        MeasureTheory.integral_const_mul,
        integral_Ioi_exp_neg_mul_cos (by positivity : 0 < (2 * (m : ℝ) + 1) * Real.pi)
          (2 * Real.pi * x),
        Finset.sum_range_succ]
      congr 1
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hden_ne : (2 * (m : ℝ) + 1) ^ 2 + 4 * x ^ 2 ≠ 0 := by positivity
      have hden_pi_ne : ((2 * (m : ℝ) + 1) * Real.pi) ^ 2 + (2 * Real.pi * x) ^ 2 ≠ 0 := by
        positivity
      field_simp [hpi_ne, hden_ne, hden_pi_ne]
      ring
  have hRHS := (cosh_partial_fraction_tendsto x).congr (fun N => (hGN_int N).symm)
  exact tendsto_nhds_unique hDCT hRHS

/-! ### Step 4: Half-line Gaussian cosine-product integral -/

private lemma integral_even_complex {g : ℝ → ℂ} (hg : Integrable g)
    (heven : ∀ x : ℝ, g (-x) = g x) :
    (∫ x : ℝ, g x) = 2 * ∫ x in Set.Ioi (0 : ℝ), g x := by
  have hsplit : (∫ x : ℝ, g x) =
      (∫ x in Set.Iic (0 : ℝ), g x) + (∫ x in Set.Ioi (0 : ℝ), g x) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg.integrableOn hg.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ]
  have hleft : (∫ x in Set.Iic (0 : ℝ), g x) = ∫ x in Set.Ioi (0 : ℝ), g x := by
    have hcongr : (∫ x in Set.Iic (0 : ℝ), g x) = ∫ x in Set.Iic (0 : ℝ), g (-x) :=
      setIntegral_congr_fun measurableSet_Iic (fun x _ => (heven x).symm)
    rw [hcongr, integral_comp_neg_Iic, neg_zero]
  rw [hsplit, hleft, two_mul]

private lemma cpow_inv_half_of_pos {w : ℝ} (hw : 0 < w) :
    (((Real.pi : ℂ) / ((Real.pi : ℂ) * (w : ℂ))) ^ (1 / 2 : ℂ)) =
      1 / ((Real.sqrt w : ℝ) : ℂ) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hdiv : (Real.pi : ℂ) / ((Real.pi : ℂ) * (w : ℂ)) = ((w⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp [hpi_ne, hw_ne]
  rw [hdiv]
  have hcpow : (((w⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (((w⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hc := (Complex.ofReal_cpow (inv_nonneg.mpr hw.le) (1 / 2 : ℝ)).symm
    push_cast at hc ⊢
    exact hc
  rw [hcpow, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  push_cast
  ring

private lemma gaussian_cos_cos_half_line {w : ℝ} (hw : 0 < w) (t : ℂ) (y : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ),
      2 * Complex.cos ((Real.pi : ℂ) * t * (x : ℂ)) *
        Complex.cos (2 * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ)) *
        Complex.exp (-((Real.pi : ℂ) * (w : ℂ) * (x : ℂ) ^ 2))) =
      1 / ((Real.sqrt w : ℝ) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * t ^ 2 / (4 * (w : ℂ)))) *
        Complex.cos ((Real.pi : ℂ) * (Complex.I * t / (w : ℂ)) * (y : ℂ)) *
        Complex.exp (-((Real.pi : ℂ) * ((w⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2)) := by
  set b : ℂ := (Real.pi : ℂ) * (w : ℂ)
  have hb_re : 0 < b.re := by
    dsimp [b]
    have : ((Real.pi * w : ℝ) : ℂ).re = Real.pi * w := Complex.ofReal_re _
    push_cast at this
    rw [this]
    exact mul_pos Real.pi_pos hw
  set ωp : ℂ := (Real.pi : ℂ) * (t + 2 * (y : ℂ))
  set ωm : ℂ := (Real.pi : ℂ) * (t - 2 * (y : ℂ))
  let term : ℂ → ℝ → ℂ := fun ω x =>
    Complex.exp (Complex.I * ω * (x : ℂ)) * Complex.exp (-b * (x : ℂ) ^ 2)
  have hterm_int : ∀ ω : ℂ, Integrable (term ω) := by
    intro ω
    have hi := integrable_cexp_quadratic (b := b) (c := Complex.I * ω) (d := 0) hb_re
    refine hi.congr (Filter.Eventually.of_forall (fun x => ?_))
    dsimp [term]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hterm_val : ∀ ω : ℂ, (∫ x : ℝ, term ω x) =
      1 / ((Real.sqrt w : ℝ) : ℂ) * Complex.exp (-ω ^ 2 / (4 * b)) := by
    intro ω
    have hf := fourierIntegral_gaussian hb_re ω
    dsimp [term]
    rw [hf, cpow_inv_half_of_pos hw]
  let g : ℝ → ℂ := fun x =>
    Complex.cos ((Real.pi : ℂ) * t * (x : ℂ)) *
      Complex.cos (2 * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ)) *
      Complex.exp (-b * (x : ℂ) ^ 2)
  have hg_decomp : ∀ x : ℝ,
      g x = (1 / 4 : ℂ) * (term ωp x + term (-ωp) x + term ωm x + term (-ωm) x) := by
    intro x
    dsimp [g, term, ωp, ωm]
    rw [Complex.cos, Complex.cos]
    simp only [← Complex.exp_add]
    have he1 : (Real.pi : ℂ) * t * (x : ℂ) * Complex.I +
        2 * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ) * Complex.I + -b * (x : ℂ) ^ 2 =
      Complex.I * ((Real.pi : ℂ) * (t + 2 * (y : ℂ))) * (x : ℂ) + -b * (x : ℂ) ^ 2 := by ring
    have he2 : -((Real.pi : ℂ) * t * (x : ℂ)) * Complex.I +
        -(2 * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ)) * Complex.I + -b * (x : ℂ) ^ 2 =
      Complex.I * (-((Real.pi : ℂ) * (t + 2 * (y : ℂ)))) * (x : ℂ) + -b * (x : ℂ) ^ 2 := by ring
    have he3 : (Real.pi : ℂ) * t * (x : ℂ) * Complex.I +
        -(2 * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ)) * Complex.I + -b * (x : ℂ) ^ 2 =
      Complex.I * ((Real.pi : ℂ) * (t - 2 * (y : ℂ))) * (x : ℂ) + -b * (x : ℂ) ^ 2 := by ring
    have he4 : -((Real.pi : ℂ) * t * (x : ℂ)) * Complex.I +
        2 * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ) * Complex.I + -b * (x : ℂ) ^ 2 =
      Complex.I * (-((Real.pi : ℂ) * (t - 2 * (y : ℂ)))) * (x : ℂ) + -b * (x : ℂ) ^ 2 := by ring
    rw [← he1, ← he2, ← he3, ← he4]
    simp only [Complex.exp_add]
    ring
  have hg_int : Integrable g := by
    have h4 := (((hterm_int ωp).add (hterm_int (-ωp))).add (hterm_int ωm)).add (hterm_int (-ωm))
    exact (h4.const_mul (1 / 4 : ℂ)).congr (Filter.Eventually.of_forall (fun x => (hg_decomp x).symm))
  have hg_even : ∀ x : ℝ, g (-x) = g x := by
    intro x
    dsimp [g]
    push_cast
    have hc1 : Complex.cos ((Real.pi : ℂ) * t * -(x : ℂ)) =
        Complex.cos ((Real.pi : ℂ) * t * (x : ℂ)) := by
      rw [show (Real.pi : ℂ) * t * -(x : ℂ) = -((Real.pi : ℂ) * t * (x : ℂ)) by ring,
        Complex.cos_neg]
    have hc2 : Complex.cos (2 * (Real.pi : ℂ) * -(x : ℂ) * (y : ℂ)) =
        Complex.cos (2 * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ)) := by
      rw [show 2 * (Real.pi : ℂ) * -(x : ℂ) * (y : ℂ) =
          -(2 * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ)) by ring, Complex.cos_neg]
    have hc3 : (-(x : ℂ)) ^ 2 = (x : ℂ) ^ 2 := by ring
    rw [hc1, hc2, hc3]
  have h_half : (∫ x in Set.Ioi (0 : ℝ),
      2 * Complex.cos ((Real.pi : ℂ) * t * (x : ℂ)) *
        Complex.cos (2 * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ)) *
        Complex.exp (-((Real.pi : ℂ) * (w : ℂ) * (x : ℂ) ^ 2))) = ∫ x : ℝ, g x := by
    have hpull : (fun x : ℝ =>
        2 * Complex.cos ((Real.pi : ℂ) * t * (x : ℂ)) *
          Complex.cos (2 * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ)) *
          Complex.exp (-((Real.pi : ℂ) * (w : ℂ) * (x : ℂ) ^ 2))) =
      (fun x : ℝ => (2 : ℂ) * g x) := by
      ext x; dsimp [g]
      rw [show -((Real.pi : ℂ) * (w : ℂ) * (x : ℂ) ^ 2) = -b * (x : ℂ) ^ 2 by dsimp [b]; ring]
      ring
    rw [hpull, MeasureTheory.integral_const_mul, ← integral_even_complex hg_int hg_even]
  rw [h_half]
  have h_eval : (∫ x : ℝ, g x) =
      (1 / 4 : ℂ) * ((∫ x : ℝ, term ωp x) + (∫ x : ℝ, term (-ωp) x) +
        (∫ x : ℝ, term ωm x) + (∫ x : ℝ, term (-ωm) x)) := by
    have hcongr : (∫ x : ℝ, g x) =
        ∫ x : ℝ, (1 / 4 : ℂ) * (term ωp x + term (-ωp) x + term ωm x + term (-ωm) x) :=
      integral_congr_ae (Filter.Eventually.of_forall hg_decomp)
    have hi12 : Integrable (fun x : ℝ => term ωp x + term (-ωp) x) :=
      (hterm_int ωp).add (hterm_int (-ωp))
    have hi123 : Integrable (fun x : ℝ => term ωp x + term (-ωp) x + term ωm x) :=
      hi12.add (hterm_int ωm)
    rw [hcongr, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hi123 (hterm_int (-ωm)),
      MeasureTheory.integral_add hi12 (hterm_int ωm),
      MeasureTheory.integral_add (hterm_int ωp) (hterm_int (-ωp))]
  rw [h_eval, hterm_val ωp, hterm_val (-ωp), hterm_val ωm, hterm_val (-ωm)]
  simp only [neg_sq]
  rw [Complex.cos]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have h_inv_w : ((w⁻¹ : ℝ) : ℂ) = (w : ℂ)⁻¹ := by push_cast; rfl
  rw [h_inv_w]
  have hexp_p : -ωp ^ 2 / (4 * b) =
      -((Real.pi : ℂ) * t ^ 2 / (4 * (w : ℂ))) +
        ((Real.pi : ℂ) * (Complex.I * t / (w : ℂ)) * (y : ℂ) * Complex.I) +
        (-((Real.pi : ℂ) * (w : ℂ)⁻¹ * (y : ℂ) ^ 2)) := by
    dsimp [ωp, b]
    field_simp [hpi_ne, hw_ne]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hexp_m : -ωm ^ 2 / (4 * b) =
      -((Real.pi : ℂ) * t ^ 2 / (4 * (w : ℂ))) +
        (-((Real.pi : ℂ) * (Complex.I * t / (w : ℂ)) * (y : ℂ)) * Complex.I) +
        (-((Real.pi : ℂ) * (w : ℂ)⁻¹ * (y : ℂ) ^ 2)) := by
    dsimp [ωm, b]
    field_simp [hpi_ne, hw_ne]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hexp_p, hexp_m]
  simp only [Complex.exp_add]
  ring

end Entry1431Helpers

theorem solution (w : ℝ) (hw : 0 < w) (t : ℂ) :
    phiW (w : ℂ) t = 1 / ((Real.sqrt w : ℝ) : ℂ) * Complex.exp (-((Real.pi : ℂ) * (t) ^ 2 / (4 * (w : ℂ)))) * phiW ((w⁻¹ : ℝ) : ℂ) (Complex.I * t / (w : ℂ)) := by
  let K : ℝ → ℝ → ℂ := fun x y =>
    2 * Complex.cos ((Real.pi : ℂ) * t * (x : ℂ)) *
      Complex.cos (2 * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ)) /
      Complex.cosh ((Real.pi : ℂ) * (y : ℂ)) *
      Complex.exp (-((Real.pi : ℂ) * (w : ℂ) * (x : ℂ) ^ 2))
  -- Joint integrability of Function.uncurry K on Ioi 0 × Ioi 0
  let f1 : ℝ → ℝ := fun x => 4 * Real.exp (-Real.pi * w * x ^ 2 + Real.pi * ‖t‖ * x)
  let f2 : ℝ → ℝ := fun y => Real.exp (-Real.pi * y)
  have hf1_int : Integrable f1 (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hb_re : 0 < ((Real.pi : ℂ) * (w : ℂ)).re := by
      have : ((Real.pi * w : ℝ) : ℂ).re = Real.pi * w := Complex.ofReal_re _
      push_cast at this
      rw [this]
      exact mul_pos Real.pi_pos hw
    have hcexp := (integrable_cexp_quadratic
      (b := (Real.pi : ℂ) * (w : ℂ)) (c := (Real.pi : ℂ) * (‖t‖ : ℂ)) (d := 0) hb_re).norm
    have hreal : Integrable (fun x : ℝ => Real.exp (-Real.pi * w * x ^ 2 + Real.pi * ‖t‖ * x)) := by
      refine hcexp.congr (Filter.Eventually.of_forall (fun x => ?_))
      dsimp only
      rw [Complex.norm_exp]
      congr 1
      have hre : ((-((Real.pi * w : ℝ) * x ^ 2) + (Real.pi * ‖t‖ : ℝ) * x + 0 : ℝ) : ℂ).re =
          -Real.pi * w * x ^ 2 + Real.pi * ‖t‖ * x := by
        rw [Complex.ofReal_re]; ring
      push_cast at hre
      simpa [sub_eq_add_neg] using hre
    exact (hreal.const_mul 4).integrableOn
  have hf2_int : Integrable f2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_Ioi_exp_neg Real.pi_pos
  have hK_cont : Continuous (Function.uncurry K) := by
    have hcx : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    have hcy : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_snd
    have hcosh_ne : ∀ p : ℝ × ℝ, Complex.cosh ((Real.pi : ℂ) * (p.2 : ℂ)) ≠ 0 := by
      intro p
      have hc : Complex.cosh ((Real.pi : ℂ) * (p.2 : ℂ)) =
          ((Real.cosh (Real.pi * p.2) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    exact ((((continuous_const.mul
      (Complex.continuous_cos.comp ((continuous_const.mul continuous_const).mul hcx))).mul
      (Complex.continuous_cos.comp (((continuous_const.mul continuous_const).mul hcx).mul hcy))).div
      (Complex.continuous_cosh.comp (continuous_const.mul hcy)) hcosh_ne).mul
      (Complex.continuous_exp.comp
        (((continuous_const.mul continuous_const).mul (hcx.pow 2)).neg)))
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hprod : Integrable (fun p : ℝ × ℝ => f1 p.1 • f2 p.2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      hf1_int.smul_prod hf2_int
    refine hprod.mono' hK_cont.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioi (0 : ℝ)))), 0 < p.1 ∧ 0 < p.2 := by
      rw [Measure.prod_restrict]
      rw [ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
      filter_upwards with p hp
      exact hp
    filter_upwards [hae] with p ⟨hx, hy⟩
    dsimp [Function.uncurry, K, f1, f2]
    rw [norm_mul, norm_div, norm_mul, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    -- Bound ‖Complex.cos (π * t * x)‖ ≤ exp (π * ‖t‖ * x)
    have hcos_t : ‖Complex.cos ((Real.pi : ℂ) * t * (p.1 : ℂ))‖ ≤
        Real.exp (Real.pi * ‖t‖ * p.1) := by
      rw [Complex.cos, norm_div, h2]
      have he1 : ‖Complex.exp ((Real.pi : ℂ) * t * (p.1 : ℂ) * Complex.I)‖ ≤
          Real.exp (Real.pi * ‖t‖ * p.1) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        calc ((Real.pi : ℂ) * t * (p.1 : ℂ) * Complex.I).re
            ≤ ‖(Real.pi : ℂ) * t * (p.1 : ℂ) * Complex.I‖ := Complex.re_le_norm _
          _ = Real.pi * ‖t‖ * p.1 := by
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hx.le]
      have he2 : ‖Complex.exp (-((Real.pi : ℂ) * t * (p.1 : ℂ)) * Complex.I)‖ ≤
          Real.exp (Real.pi * ‖t‖ * p.1) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        calc (-((Real.pi : ℂ) * t * (p.1 : ℂ)) * Complex.I).re
            ≤ ‖-((Real.pi : ℂ) * t * (p.1 : ℂ)) * Complex.I‖ := Complex.re_le_norm _
          _ = Real.pi * ‖t‖ * p.1 := by
              rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hx.le]
      have htri := norm_add_le
        (Complex.exp ((Real.pi : ℂ) * t * (p.1 : ℂ) * Complex.I))
        (Complex.exp (-((Real.pi : ℂ) * t * (p.1 : ℂ)) * Complex.I))
      linarith
    -- Bound ‖Complex.cos (2 * π * x * y)‖ ≤ 1
    have hcos_xy : ‖Complex.cos (2 * (Real.pi : ℂ) * (p.1 : ℂ) * (p.2 : ℂ))‖ ≤ 1 := by
      have hc : 2 * (Real.pi : ℂ) * (p.1 : ℂ) * (p.2 : ℂ) =
          ((2 * Real.pi * p.1 * p.2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    -- Bound 1 / ‖Complex.cosh (π * y)‖ ≤ 2 * exp (-π * y)
    have hcosh_y : ‖Complex.cosh ((Real.pi : ℂ) * (p.2 : ℂ))‖ =
        Real.cosh (Real.pi * p.2) := by
      have hc : (Real.pi : ℂ) * (p.2 : ℂ) = ((Real.pi * p.2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, ← Complex.ofReal_cosh, Complex.norm_real,
        Real.norm_of_nonneg (Real.cosh_pos _).le]
    rw [hcosh_y]
    have hcosh_lb : Real.exp (Real.pi * p.2) / 2 ≤ Real.cosh (Real.pi * p.2) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(Real.pi * p.2))]
    -- Norm of Gaussian factor
    have hexp_w : ‖Complex.exp (-((Real.pi : ℂ) * (w : ℂ) * (p.1 : ℂ) ^ 2))‖ =
        Real.exp (-Real.pi * w * p.1 ^ 2) := by
      have hc : -((Real.pi : ℂ) * (w : ℂ) * (p.1 : ℂ) ^ 2) =
          ((-Real.pi * w * p.1 ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hexp_w]
    -- Combine bounds
    have hnum_ub : 2 * ‖Complex.cos ((Real.pi : ℂ) * t * (p.1 : ℂ))‖ *
        ‖Complex.cos (2 * (Real.pi : ℂ) * (p.1 : ℂ) * (p.2 : ℂ))‖ ≤
        2 * Real.exp (Real.pi * ‖t‖ * p.1) := by
      have h1 : 2 * ‖Complex.cos ((Real.pi : ℂ) * t * (p.1 : ℂ))‖ ≤
          2 * Real.exp (Real.pi * ‖t‖ * p.1) := by linarith
      calc 2 * ‖Complex.cos ((Real.pi : ℂ) * t * (p.1 : ℂ))‖ *
            ‖Complex.cos (2 * (Real.pi : ℂ) * (p.1 : ℂ) * (p.2 : ℂ))‖
          ≤ (2 * Real.exp (Real.pi * ‖t‖ * p.1)) * 1 :=
            mul_le_mul h1 hcos_xy (norm_nonneg _) (by positivity)
        _ = 2 * Real.exp (Real.pi * ‖t‖ * p.1) := mul_one _
    have hdiv_ub : 2 * ‖Complex.cos ((Real.pi : ℂ) * t * (p.1 : ℂ))‖ *
        ‖Complex.cos (2 * (Real.pi : ℂ) * (p.1 : ℂ) * (p.2 : ℂ))‖ /
        Real.cosh (Real.pi * p.2) ≤
        4 * Real.exp (Real.pi * ‖t‖ * p.1) * Real.exp (-Real.pi * p.2) := by
      have he_py_pos : 0 < Real.exp (Real.pi * p.2) / 2 := by positivity
      calc 2 * ‖Complex.cos ((Real.pi : ℂ) * t * (p.1 : ℂ))‖ *
            ‖Complex.cos (2 * (Real.pi : ℂ) * (p.1 : ℂ) * (p.2 : ℂ))‖ /
            Real.cosh (Real.pi * p.2)
          ≤ (2 * Real.exp (Real.pi * ‖t‖ * p.1)) / (Real.exp (Real.pi * p.2) / 2) :=
            div_le_div₀ (by positivity) hnum_ub he_py_pos hcosh_lb
        _ = 4 * Real.exp (Real.pi * ‖t‖ * p.1) * Real.exp (-Real.pi * p.2) := by
            have he_inv : (Real.exp (Real.pi * p.2))⁻¹ = Real.exp (-Real.pi * p.2) := by
              rw [← Real.exp_neg]; congr 1; ring
            have hne : Real.exp (Real.pi * p.2) ≠ 0 := (Real.exp_pos _).ne'
            rw [div_div_eq_mul_div, div_eq_mul_inv, he_inv]
            ring
    calc (2 * ‖Complex.cos ((Real.pi : ℂ) * t * (p.1 : ℂ))‖ *
          ‖Complex.cos (2 * (Real.pi : ℂ) * (p.1 : ℂ) * (p.2 : ℂ))‖ /
          Real.cosh (Real.pi * p.2)) * Real.exp (-Real.pi * w * p.1 ^ 2)
        ≤ (4 * Real.exp (Real.pi * ‖t‖ * p.1) * Real.exp (-Real.pi * p.2)) *
          Real.exp (-Real.pi * w * p.1 ^ 2) :=
          mul_le_mul_of_nonneg_right hdiv_ub (Real.exp_pos _).le
      _ = 4 * (Real.exp (-Real.pi * w * p.1 ^ 2) * Real.exp (Real.pi * ‖t‖ * p.1)) *
          Real.exp (-Real.pi * p.2) := by ring
      _ = 4 * Real.exp (-Real.pi * w * p.1 ^ 2 + Real.pi * ‖t‖ * p.1) *
          Real.exp (-Real.pi * p.2) := by rw [← Real.exp_add]
  -- Fubini swap!
  have hswap := MeasureTheory.integral_integral_swap hK_int
  -- Evaluate LHS of hswap: ∫ x > 0, ∫ y > 0, K x y = phiW w t
  have hLHS : (∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), K x y) = phiW (w : ℂ) t := by
    dsimp [phiW]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    have hpull_y : (fun y : ℝ => K x y) =
        (fun y : ℝ => (Complex.cos ((Real.pi : ℂ) * t * (x : ℂ)) *
          Complex.exp (-((Real.pi : ℂ) * (w : ℂ) * (x : ℂ) ^ 2))) *
          (((2 * Real.cos (2 * Real.pi * x * y) / Real.cosh (Real.pi * y) : ℝ) : ℂ))) := by
      ext y
      dsimp [K]
      push_cast
      ring
    have hofr : (∫ y in Set.Ioi (0 : ℝ),
        ((2 * Real.cos (2 * Real.pi * x * y) / Real.cosh (Real.pi * y) : ℝ) : ℂ)) =
      ((∫ y in Set.Ioi (0 : ℝ),
        2 * Real.cos (2 * Real.pi * x * y) / Real.cosh (Real.pi * y) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hpull_y, MeasureTheory.integral_const_mul, hofr,
      fourier_cosine_sech_real x]
    push_cast
    ring
  -- Evaluate RHS of hswap: ∫ y > 0, ∫ x > 0, K x y = ... * phiW (w⁻¹) (I * t / w)
  have hRHS : (∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ), K x y) =
      1 / ((Real.sqrt w : ℝ) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * t ^ 2 / (4 * (w : ℂ)))) *
        phiW ((w⁻¹ : ℝ) : ℂ) (Complex.I * t / (w : ℂ)) := by
    have hinner : ∀ y : ℝ,
        (∫ x in Set.Ioi (0 : ℝ), K x y) =
          (1 / ((Real.sqrt w : ℝ) : ℂ) *
            Complex.exp (-((Real.pi : ℂ) * t ^ 2 / (4 * (w : ℂ))))) *
          (Complex.cos ((Real.pi : ℂ) * (Complex.I * t / (w : ℂ)) * (y : ℂ)) /
            Complex.cosh ((Real.pi : ℂ) * (y : ℂ)) *
            Complex.exp (-((Real.pi : ℂ) * ((w⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2))) := by
      intro y
      have hpull_x : (fun x : ℝ => K x y) =
          (fun x : ℝ => (1 / Complex.cosh ((Real.pi : ℂ) * (y : ℂ))) *
            (2 * Complex.cos ((Real.pi : ℂ) * t * (x : ℂ)) *
              Complex.cos (2 * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ)) *
              Complex.exp (-((Real.pi : ℂ) * (w : ℂ) * (x : ℂ) ^ 2)))) := by
        ext x; dsimp [K]; ring
      rw [hpull_x, MeasureTheory.integral_const_mul, gaussian_cos_cos_half_line hw t y]
      ring
    have hcongr : (∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ), K x y) =
        ∫ y in Set.Ioi (0 : ℝ),
          (1 / ((Real.sqrt w : ℝ) : ℂ) *
            Complex.exp (-((Real.pi : ℂ) * t ^ 2 / (4 * (w : ℂ))))) *
          (Complex.cos ((Real.pi : ℂ) * (Complex.I * t / (w : ℂ)) * (y : ℂ)) /
            Complex.cosh ((Real.pi : ℂ) * (y : ℂ)) *
            Complex.exp (-((Real.pi : ℂ) * ((w⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y _ => hinner y)
    rw [hcongr, MeasureTheory.integral_const_mul]
    rfl
  rw [← hLHS, hswap, hRHS]
