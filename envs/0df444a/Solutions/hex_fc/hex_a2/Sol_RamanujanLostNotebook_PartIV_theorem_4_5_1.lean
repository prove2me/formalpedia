-- Prove2me | solution 1 for RamanujanLostNotebook.PartIV.theorem_4_5_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-10T04:25:34.758147+00:00
-- url     : https://prove2.me/submissions/e4529602-a098-4939-a385-9c480b18f81d

import Definitions.hex_c5.hex_f7.Def_RamanujanLostNotebook_PartIV_ch04_ramanujanGammaH

set_option autoImplicit false

open RamanujanLostNotebook.PartIV

section KaratsubaMonotonicityHelpers

private noncomputable def stirlingRatio (k : ℕ) : ℝ :=
  Stirling.stirlingSeq k / Real.sqrt Real.pi

private noncomputable def stirlingRatioR (x : ℝ) : ℝ :=
  Real.Gamma (1 + x) / (Real.sqrt (2 * x) * (x / Real.exp 1) ^ x * Real.sqrt Real.pi)

private noncomputable def ramanujanGammaG (x : ℝ) : ℝ :=
  ((Real.exp 1 / x) ^ x * Real.Gamma (1 + x) / Real.sqrt Real.pi) ^ (6 : ℕ)

private noncomputable def phiLo (x : ℝ) : ℝ :=
  1 / (12 * x) - 1 / (360 * x ^ 3) + 1 / (1260 * x ^ 5) - 1 / (1680 * x ^ 7)

private noncomputable def phiHi (x : ℝ) : ℝ :=
  1 / (12 * x) - 1 / (360 * x ^ 3) + 1 / (1260 * x ^ 5)

private noncomputable def psiLo (y : ℝ) : ℝ :=
  1 / (2 * y) - 1 / (12 * y ^ 2) + 1 / (120 * y ^ 4) - 1 / (252 * y ^ 6)

private noncomputable def logGamma : ℝ → ℝ :=
  Real.log ∘ Real.Gamma

private noncomputable def psi : ℝ → ℝ :=
  deriv logGamma

private lemma stirlingRatioR_pos {x : ℝ} (hx : 0 < x) : 0 < stirlingRatioR x := by
  dsimp [stirlingRatioR]
  have hG : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith)
  have h2x : 0 < 2 * x := by positivity
  have hxe : 0 < x / Real.exp 1 := div_pos hx (Real.exp_pos 1)
  have hrp : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos hxe x
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma stirlingRatioR_nat {k : ℕ} :
    stirlingRatioR (k : ℝ) = stirlingRatio k := by
  dsimp [stirlingRatioR, stirlingRatio, Stirling.stirlingSeq]
  rw [show (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial, Real.rpow_natCast]
  ring

private lemma ramanujanGammaG_pos {x : ℝ} (hx : 0 < x) : 0 < ramanujanGammaG x := by
  dsimp [ramanujanGammaG]
  have hG : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith)
  have hex : 0 < Real.exp 1 / x := div_pos (Real.exp_pos 1) hx
  have hrp : 0 < (Real.exp 1 / x) ^ x := Real.rpow_pos_of_pos hex x
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma ramanujanGammaG_eq {x : ℝ} (hx : 0 < x) :
    ramanujanGammaG x = 8 * x ^ 3 * stirlingRatioR x ^ 6 := by
  dsimp [ramanujanGammaG, stirlingRatioR]
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h2x_pos : (0 : ℝ) < 2 * x := by positivity
  have hpi_sqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hex_pos : (0 : ℝ) < (Real.exp 1) ^ x := Real.rpow_pos_of_pos he_pos x
  have hxx_pos : (0 : ℝ) < x ^ x := Real.rpow_pos_of_pos hx x
  rw [Real.div_rpow he_pos.le hx.le x, Real.div_rpow hx.le he_pos.le x]
  have hsqrt6 : Real.sqrt (2 * x) ^ 6 = 8 * x ^ 3 := by
    calc Real.sqrt (2 * x) ^ 6
        = (Real.sqrt (2 * x) ^ 2) ^ 3 := by ring
      _ = (2 * x) ^ 3 := by rw [Real.sq_sqrt h2x_pos.le]
      _ = 8 * x ^ 3 := by ring
  have hsq2x_ne : Real.sqrt (2 * x) ≠ 0 := Real.sqrt_ne_zero'.mpr h2x_pos
  have hbase : Real.exp 1 ^ x / x ^ x * Real.Gamma (1 + x) / Real.sqrt Real.pi =
      Real.sqrt (2 * x) * (Real.Gamma (1 + x) / (Real.sqrt (2 * x) * (x ^ x / Real.exp 1 ^ x) * Real.sqrt Real.pi)) := by
    field_simp [hpi_sqrt, hx.ne', hex_pos.ne', hxx_pos.ne', hsq2x_ne]
  rw [hbase, mul_pow, hsqrt6]

private lemma log_stirlingRatioR_eq {x : ℝ} (hx : 0 < x) :
    Real.log (stirlingRatioR x) =
      logGamma (1 + x) - (1 / 2 : ℝ) * Real.log (2 * x) -
        x * Real.log x + x - Real.log (Real.sqrt Real.pi) := by
  dsimp [stirlingRatioR, logGamma]
  have hG_pos : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith)
  have h2x_pos : 0 < 2 * x := by positivity
  have hxe_pos : 0 < x / Real.exp 1 := div_pos hx (Real.exp_pos 1)
  have hrp_pos : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos hxe_pos x
  have hpi_sqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsq2x_ne : Real.sqrt (2 * x) ≠ 0 := Real.sqrt_ne_zero'.mpr h2x_pos
  rw [Real.log_div hG_pos.ne' (mul_ne_zero (mul_ne_zero hsq2x_ne hrp_pos.ne') hpi_sqrt),
    Real.log_mul (mul_ne_zero hsq2x_ne hrp_pos.ne') hpi_sqrt,
    Real.log_mul hsq2x_ne hrp_pos.ne',
    Real.log_sqrt h2x_pos.le,
    Real.log_rpow hxe_pos x,
    Real.log_div hx.ne' (Real.exp_pos 1).ne',
    Real.log_exp]
  ring

private lemma log_stirlingRatioR_sub {x : ℝ} (hx : 0 < x) :
    Real.log (stirlingRatioR x) - Real.log (stirlingRatioR (x + 1)) =
      (x + 1 / 2) * Real.log (1 + 1 / x) - 1 := by
  have hx1 : 0 < x + 1 := by linarith
  rw [log_stirlingRatioR_eq hx, log_stirlingRatioR_eq hx1]
  have hG_step : logGamma (1 + (x + 1)) = Real.log (x + 1) + logGamma (1 + x) := by
    dsimp [logGamma]
    have h1x : 0 < 1 + x := by linarith
    rw [show 1 + (x + 1) = (1 + x) + 1 by ring,
      Real.Gamma_add_one h1x.ne',
      Real.log_mul h1x.ne' (Real.Gamma_pos_of_pos h1x).ne',
      show 1 + x = x + 1 by ring]
  have hlog2x : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) hx.ne'
  have hlog2x1 : Real.log (2 * (x + 1)) = Real.log 2 + Real.log (x + 1) :=
    Real.log_mul (by norm_num) hx1.ne'
  have hlog_rat : Real.log (1 + 1 / x) = Real.log (x + 1) - Real.log x := by
    have heq : 1 + 1 / x = (x + 1) / x := by field_simp [hx.ne']
    rw [heq, Real.log_div hx1.ne' hx.ne']
  rw [hG_step, hlog2x, hlog2x1, hlog_rat]
  ring

private lemma log_stirlingRatio_tendsto :
    Filter.Tendsto (fun k : ℕ => Real.log (stirlingRatio k)) Filter.atTop (nhds 0) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hrat : Filter.Tendsto stirlingRatio Filter.atTop (nhds 1) := by
    have hd := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
    rw [div_self hpi] at hd
    exact hd
  simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hrat

private lemma log_stirlingRatioR_add_bounds {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.log (stirlingRatio k) - 1 / (2 * (k : ℝ)) ≤
      Real.log (stirlingRatioR ((k : ℝ) + t)) ∧
    Real.log (stirlingRatioR ((k : ℝ) + t)) ≤
      Real.log (stirlingRatio k) + 1 / (2 * (k : ℝ)) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set m : ℝ := (k : ℝ)
  have hm_pos : 0 < m := by linarith
  have hmt_pos : 0 < m + t := by linarith
  have hm1_pos : 0 < m + 1 := by linarith
  have hm1t_pos : 0 < m + 1 + t := by linarith
  have h1mt : 0 ≤ 1 - t := by linarith
  have hconv_hi : logGamma (m + 1 + t) ≤ logGamma (m + 1) + t * Real.log (m + 1) := by
    have hc := Real.convexOn_log_Gamma.2
      (show (0 : ℝ) < m + 1 by linarith)
      (show (0 : ℝ) < m + 2 by linarith)
      h1mt ht0 (by ring)
    simp only [smul_eq_mul] at hc
    have hpt : (1 - t) * (m + 1) + t * (m + 2) = m + 1 + t := by ring
    rw [hpt] at hc
    have hg2 : Real.log (Real.Gamma (m + 2)) = Real.log (m + 1) + logGamma (m + 1) := by
      dsimp [logGamma]
      rw [show m + 2 = (m + 1) + 1 by ring,
        Real.Gamma_add_one hm1_pos.ne',
        Real.log_mul hm1_pos.ne' (Real.Gamma_pos_of_pos hm1_pos).ne']
    change logGamma (m + 1 + t) ≤ (1 - t) * logGamma (m + 1) + t * Real.log (Real.Gamma (m + 2)) at hc
    rw [hg2] at hc
    linarith
  have hconv_lo : logGamma (m + 1) + t * Real.log (m + t) ≤ logGamma (m + 1 + t) := by
    have hc := Real.convexOn_log_Gamma.2
      (show (0 : ℝ) < m + t by linarith)
      (show (0 : ℝ) < m + 1 + t by linarith)
      ht0 h1mt (by ring)
    simp only [smul_eq_mul] at hc
    have hpt : t * (m + t) + (1 - t) * (m + 1 + t) = m + 1 := by ring
    rw [hpt] at hc
    have hgt : Real.log (Real.Gamma (m + t)) = logGamma (m + 1 + t) - Real.log (m + t) := by
      have : logGamma (m + 1 + t) = Real.log (m + t) + Real.log (Real.Gamma (m + t)) := by
        dsimp [logGamma]
        rw [show m + 1 + t = (m + t) + 1 by ring,
          Real.Gamma_add_one hmt_pos.ne',
          Real.log_mul hmt_pos.ne' (Real.Gamma_pos_of_pos hmt_pos).ne']
      linarith
    change logGamma (m + 1) ≤ t * Real.log (Real.Gamma (m + t)) + (1 - t) * logGamma (m + 1 + t) at hc
    rw [hgt] at hc
    linarith
  have hdiff : Real.log (stirlingRatioR (m + t)) - Real.log (stirlingRatio k) =
      (logGamma (m + 1 + t) - logGamma (m + 1)) -
        (m + 1 / 2) * Real.log (1 + t / m) - t * Real.log (m + t) + t := by
    rw [← stirlingRatioR_nat, show ((k : ℝ)) = m by rfl,
      log_stirlingRatioR_eq hmt_pos, log_stirlingRatioR_eq hm_pos]
    have hl2mt : Real.log (2 * (m + t)) = Real.log 2 + Real.log (m + t) :=
      Real.log_mul (by norm_num) hmt_pos.ne'
    have hl2m : Real.log (2 * m) = Real.log 2 + Real.log m :=
      Real.log_mul (by norm_num) hm_pos.ne'
    have hlrat : Real.log (1 + t / m) = Real.log (m + t) - Real.log m := by
      have : 1 + t / m = (m + t) / m := by field_simp [hm_pos.ne']
      rw [this, Real.log_div hmt_pos.ne' hm_pos.ne']
    rw [hl2mt, hl2m, hlrat, show 1 + (m + t) = m + 1 + t by ring, show 1 + m = m + 1 by ring]
    ring
  have h1tm_pos : 0 < 1 + t / m := by positivity
  have hlog_ub : Real.log (1 + t / m) ≤ t / m := by
    have h := Real.log_le_sub_one_of_pos h1tm_pos
    linarith
  have hlog_lb : t / (m + t) ≤ Real.log (1 + t / m) := by
    have h := Real.one_sub_inv_le_log_of_pos h1tm_pos
    have heq : 1 - (1 + t / m)⁻¹ = t / (m + t) := by
      have : 1 + t / m = (m + t) / m := by field_simp [hm_pos.ne']
      rw [this, inv_div]
      field_simp [hmt_pos.ne']
      ring
    linarith
  change Real.log (stirlingRatio k) - 1 / (2 * m) ≤ Real.log (stirlingRatioR (m + t)) ∧
    Real.log (stirlingRatioR (m + t)) ≤ Real.log (stirlingRatio k) + 1 / (2 * m)
  constructor
  · have h1 : -(m + 1 / 2) * (t / m) + t ≤
        Real.log (stirlingRatioR (m + t)) - Real.log (stirlingRatio k) := by
      have hm_mul : (m + 1 / 2) * Real.log (1 + t / m) ≤ (m + 1 / 2) * (t / m) :=
        mul_le_mul_of_nonneg_left hlog_ub (by linarith)
      linarith
    have h2 : -(m + 1 / 2) * (t / m) + t = -(t / (2 * m)) := by
      field_simp [hm_pos.ne']; ring
    have h3 : t / (2 * m) ≤ 1 / (2 * m) := by
      rw [div_le_div_iff_of_pos_right (by positivity)]
      linarith
    linarith
  · have hlog_m1_mt : Real.log (m + 1) - Real.log (m + t) ≤ (1 - t) / (m + t) := by
      rw [← Real.log_div hm1_pos.ne' hmt_pos.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hmt_pos)
      have heq : (m + 1) / (m + t) - 1 = (1 - t) / (m + t) := by
        field_simp [hmt_pos.ne']; ring
      linarith
    have ht_mul : t * (Real.log (m + 1) - Real.log (m + t)) ≤ t * ((1 - t) / (m + t)) :=
      mul_le_mul_of_nonneg_left hlog_m1_mt ht0
    have hm_mul : (m + 1 / 2) * (t / (m + t)) ≤ (m + 1 / 2) * Real.log (1 + t / m) :=
      mul_le_mul_of_nonneg_left hlog_lb (by linarith)
    have h1 : Real.log (stirlingRatioR (m + t)) - Real.log (stirlingRatio k) ≤
        t * ((1 - t) / (m + t)) - (m + 1 / 2) * (t / (m + t)) + t := by
      linarith
    have h2 : t * ((1 - t) / (m + t)) - (m + 1 / 2) * (t / (m + t)) + t =
        t / (2 * (m + t)) := by
      field_simp [hmt_pos.ne']; ring
    have h3 : t / (2 * (m + t)) ≤ 1 / (2 * m) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma log_stirlingRatioR_shift_tendsto {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun M : ℕ => Real.log (stirlingRatioR (x + (M : ℝ))))
      Filter.atTop (nhds 0) := by
  set n : ℕ := Nat.floor x
  set t : ℝ := x - (n : ℝ)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    have := Nat.floor_le hx.le
    linarith
  have ht1 : t ≤ 1 := by
    dsimp [t]
    have := (Nat.lt_floor_add_one x).le
    linarith
  have hlog_n : Filter.Tendsto (fun M : ℕ => Real.log (stirlingRatio (n + M)))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, add_comm] using
      log_stirlingRatio_tendsto.comp (Filter.tendsto_add_atTop_nat n)
  have hinv_n : Filter.Tendsto (fun M : ℕ => 1 / (2 * ((n + M : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 := (h1.const_mul (1 / 2 : ℝ)).comp (Filter.tendsto_add_atTop_nat n)
    rw [mul_zero] at h2
    refine h2.congr (fun M => ?_)
    dsimp [Function.comp_apply]
    rw [add_comm]
    ring
  have hlo_t : Filter.Tendsto
      (fun M : ℕ => Real.log (stirlingRatio (n + M)) - 1 / (2 * ((n + M : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using hlog_n.sub hinv_n
  have hhi_t : Filter.Tendsto
      (fun M : ℕ => Real.log (stirlingRatio (n + M)) + 1 / (2 * ((n + M : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using hlog_n.add hinv_n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hrew : x + (M : ℝ) = ((n + M : ℕ) : ℝ) + t := by
      dsimp [t]; push_cast; ring
    rw [hrew]
    exact (log_stirlingRatioR_add_bounds (by omega) ht0 ht1).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hrew : x + (M : ℝ) = ((n + M : ℕ) : ℝ) + t := by
      dsimp [t]; push_cast; ring
    rw [hrew]
    exact (log_stirlingRatioR_add_bounds (by omega) ht0 ht1).2

private lemma log_ratio_lower_series_11 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11) <
      Real.log ((1 + x) / (1 - x)) := by
  let f : ℝ → ℝ := fun t =>
    Real.log (1 + t) - Real.log (1 - t) -
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11)
  have hdf : ∀ t ∈ Set.Icc 0 x,
      HasDerivAt f (2 * t ^ 12 / (1 - t ^ 2)) t := by
    intro t ⟨ht0, htx⟩
    have ht1 : t < 1 := lt_of_le_of_lt htx hx1
    have h1p : 0 < 1 + t := by linarith
    have h1m : 0 < 1 - t := by linarith
    have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1p.ne'
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - t)) t := by
      have := ((hasDerivAt_id t).const_sub 1).log h1m.ne'
      simpa [neg_div] using this
    have hdp : HasDerivAt
        (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11))
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 + t ^ 10)) t := by
      have hpoly := (((((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)).add ((hasDerivAt_pow 7 t).div_const 7)).add
        ((hasDerivAt_pow 9 t).div_const 9)).add ((hasDerivAt_pow 11 t).div_const 11)
      exact (hpoly.const_mul 2).congr_deriv (by ring)
    refine ((hd1.sub hd2).sub hdp).congr_deriv ?_
    have h1m2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p.ne', h1m.ne', h1m2]
    ring
  have hsm : StrictMonoOn f (Set.Icc 0 x) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun t ht => (hdf t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hdf t ⟨ht.1.le, ht.2.le⟩).deriv]
        have ht1 : t < 1 := lt_of_lt_of_le ht.2 (le_of_lt hx1)
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
        have ht_pos : 0 < t := ht.1
        have hnum : 0 < 2 * t ^ 12 := by positivity
        exact div_pos hnum hden)
  have h0x : f 0 < f x := hsm ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  have hf0 : f 0 = 0 := by dsimp [f]; simp
  rw [hf0] at h0x
  dsimp [f] at h0x
  rw [Real.log_div (by linarith) (by linarith)]
  linarith

private lemma log_ratio_lower_series_9 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9) <
      Real.log ((1 + x) / (1 - x)) := by
  have h11 := log_ratio_lower_series_11 hx0 hx1
  have hpos : 0 < x ^ 11 / 11 := by positivity
  linarith

private lemma log_ratio_lower_series_7 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7) <
      Real.log ((1 + x) / (1 - x)) := by
  have h9 := log_ratio_lower_series_9 hx0 hx1
  have hpos : 0 < x ^ 9 / 9 := by positivity
  linarith

private lemma log_ratio_upper_series_7 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) <
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - x ^ 2))) := by
  let f : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) -
      (Real.log (1 + t) - Real.log (1 - t))
  have hdf : ∀ t ∈ Set.Icc 0 x,
      HasDerivAt f (4 * t ^ 8 / (7 * (1 - t ^ 2) ^ 2)) t := by
    intro t ⟨ht0, htx⟩
    have ht1 : t < 1 := lt_of_le_of_lt htx hx1
    have h1p : 0 < 1 + t := by linarith
    have h1m : 0 < 1 - t := by linarith
    have h1m2 : 0 < 1 - t ^ 2 := by nlinarith
    have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1p.ne'
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - t)) t := by
      have := ((hasDerivAt_id t).const_sub 1).log h1m.ne'
      simpa [neg_div] using this
    have hd_den : HasDerivAt (fun u : ℝ => 7 * (1 - u ^ 2)) (7 * (-(2 * t ^ 1))) t :=
      ((hasDerivAt_pow 2 t).const_sub 1).const_mul 7
    have hd_rat : HasDerivAt (fun u : ℝ => u ^ 7 / (7 * (1 - u ^ 2)))
        ((7 * t ^ 6 * (7 * (1 - t ^ 2)) - t ^ 7 * (7 * (-(2 * t ^ 1)))) / (7 * (1 - t ^ 2)) ^ 2) t :=
      (hasDerivAt_pow 7 t).div hd_den (by linarith)
    have hdp := ((((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)).add
      ((hasDerivAt_pow 5 t).div_const 5)).add hd_rat).const_mul 2
    refine (hdp.sub (hd1.sub hd2)).congr_deriv ?_
    field_simp [h1p.ne', h1m.ne', h1m2.ne']
    ring
  have hsm : StrictMonoOn f (Set.Icc 0 x) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun t ht => (hdf t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hdf t ⟨ht.1.le, ht.2.le⟩).deriv]
        have ht1 : t < 1 := lt_of_lt_of_le ht.2 (le_of_lt hx1)
        have h1m2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
        have hpos : 0 < t := ht.1
        positivity)
  have h0x : f 0 < f x := hsm ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  rw [hf0] at h0x
  dsimp [f] at h0x
  rw [Real.log_div (by linarith) (by linarith)]
  linarith

private lemma log_ratio_upper_series_5 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) <
      2 * (x + x ^ 3 / 3 + x ^ 5 / (5 * (1 - x ^ 2))) := by
  let f : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) -
      (Real.log (1 + t) - Real.log (1 - t))
  have hdf : ∀ t ∈ Set.Icc 0 x,
      HasDerivAt f (4 * t ^ 6 / (5 * (1 - t ^ 2) ^ 2)) t := by
    intro t ⟨ht0, htx⟩
    have ht1 : t < 1 := lt_of_le_of_lt htx hx1
    have h1p : 0 < 1 + t := by linarith
    have h1m : 0 < 1 - t := by linarith
    have h1m2 : 0 < 1 - t ^ 2 := by nlinarith
    have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1p.ne'
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - t)) t := by
      have := ((hasDerivAt_id t).const_sub 1).log h1m.ne'
      simpa [neg_div] using this
    have hd_den : HasDerivAt (fun u : ℝ => 5 * (1 - u ^ 2)) (5 * (-(2 * t ^ 1))) t :=
      ((hasDerivAt_pow 2 t).const_sub 1).const_mul 5
    have hd_rat : HasDerivAt (fun u : ℝ => u ^ 5 / (5 * (1 - u ^ 2)))
        ((5 * t ^ 4 * (5 * (1 - t ^ 2)) - t ^ 5 * (5 * (-(2 * t ^ 1)))) / (5 * (1 - t ^ 2)) ^ 2) t :=
      (hasDerivAt_pow 5 t).div hd_den (by linarith)
    have hdp := (((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)).add hd_rat).const_mul 2
    refine (hdp.sub (hd1.sub hd2)).congr_deriv ?_
    field_simp [h1p.ne', h1m.ne', h1m2.ne']
    ring
  have hsm : StrictMonoOn f (Set.Icc 0 x) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun t ht => (hdf t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hdf t ⟨ht.1.le, ht.2.le⟩).deriv]
        have ht1 : t < 1 := lt_of_lt_of_le ht.2 (le_of_lt hx1)
        have h1m2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
        have hpos : 0 < t := ht.1
        positivity)
  have h0x : f 0 < f x := hsm ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  rw [hf0] at h0x
  dsimp [f] at h0x
  rw [Real.log_div (by linarith) (by linarith)]
  linarith

private lemma prop4_bounds_real {m : ℝ} (hm : 0 < m) :
    (m + 1 / 2) * (2 * ((1 / (2 * m + 1)) + (1 / (2 * m + 1)) ^ 3 / 3 +
      (1 / (2 * m + 1)) ^ 5 / 5 + (1 / (2 * m + 1)) ^ 7 / 7 +
      (1 / (2 * m + 1)) ^ 9 / 9)) - 1 <
      Real.log (stirlingRatioR m) - Real.log (stirlingRatioR (m + 1)) ∧
    phiLo m - phiLo (m + 1) <
      Real.log (stirlingRatioR m) - Real.log (stirlingRatioR (m + 1)) ∧
    Real.log (stirlingRatioR m) - Real.log (stirlingRatioR (m + 1)) <
      phiHi m - phiHi (m + 1) := by
  rw [log_stirlingRatioR_sub hm]
  have hm1_pos : 0 < m + 1 := by linarith
  have h2m1_pos : 0 < 2 * m + 1 := by linarith
  set w : ℝ := 1 / (2 * m + 1)
  have hw0 : 0 < w := by dsimp [w]; positivity
  have hw1 : w < 1 := by dsimp [w]; rw [div_lt_one h2m1_pos]; linarith
  have hrat : (1 + w) / (1 - w) = 1 + 1 / m := by
    dsimp [w]
    have h1mw : 1 - 1 / (2 * m + 1) ≠ 0 := by
      have : 1 - 1 / (2 * m + 1) = 2 * m / (2 * m + 1) := by field_simp [h2m1_pos.ne']; ring
      rw [this]; positivity
    field_simp [h2m1_pos.ne', hm.ne', h1mw]
    ring
  have hlo_ser := log_ratio_lower_series_9 hw0 hw1
  have hhi_ser := log_ratio_upper_series_7 hw0 hw1
  rw [hrat] at hlo_ser hhi_ser
  have hmul_lo : (m + 1 / 2) * (2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / 7 + w ^ 9 / 9)) - 1 <
      (m + 1 / 2) * Real.log (1 + 1 / m) - 1 := by
    nlinarith [hlo_ser]
  refine ⟨hmul_lo, ?_, ?_⟩
  · have halg : ((m + 1 / 2) * (2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / 7 + w ^ 9 / 9)) - 1) -
        (phiLo m - phiLo (m + 1)) =
        (9660 * m ^ 12 + 57960 * m ^ 11 + 160046 * m ^ 10 + 268930 * m ^ 9 +
          306162 * m ^ 8 + 248628 * m ^ 7 + 147595 * m ^ 6 + 64533 * m ^ 5 +
          20643 * m ^ 4 + 4717 * m ^ 3 + 731 * m ^ 2 + 69 * m + 3) /
        (5040 * m ^ 7 * (m + 1) ^ 7 * (2 * m + 1) ^ 8) := by
      dsimp [phiLo, w]
      field_simp [hm.ne', hm1_pos.ne', h2m1_pos.ne']
      ring
    have hpos : 0 < ((m + 1 / 2) * (2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / 7 + w ^ 9 / 9)) - 1) -
        (phiLo m - phiLo (m + 1)) := by
      rw [halg]; positivity
    linarith
  · have hmul_hi : (m + 1 / 2) * Real.log (1 + 1 / m) - 1 <
        (m + 1 / 2) * (2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / (7 * (1 - w ^ 2)))) - 1 := by
      nlinarith [hhi_ser]
    have halg : (phiHi m - phiHi (m + 1)) -
        ((m + 1 / 2) * (2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / (7 * (1 - w ^ 2)))) - 1) =
        (652 * m ^ 8 + 2608 * m ^ 7 + 4372 * m ^ 6 + 3988 * m ^ 5 +
          2136 * m ^ 4 + 668 * m ^ 3 + 112 * m ^ 2 + 8 * m) /
        (10080 * m ^ 6 * (m + 1) ^ 6 * (2 * m + 1) ^ 4) := by
      have h1mw2_eq : 1 - w ^ 2 = 4 * m * (m + 1) / (2 * m + 1) ^ 2 := by
        dsimp [w]; field_simp [h2m1_pos.ne']; ring
      rw [h1mw2_eq]
      dsimp [phiHi, w]
      field_simp [hm.ne', hm1_pos.ne', h2m1_pos.ne']
      ring
    have hpos : 0 < (phiHi m - phiHi (m + 1)) -
        ((m + 1 / 2) * (2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / (7 * (1 - w ^ 2)))) - 1) := by
      rw [halg]; positivity
    linarith

private lemma phiLo_shift_tendsto {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun M : ℕ => phiLo (x + (M : ℝ))) Filter.atTop (nhds 0) := by
  have _ := hx
  have hat : Filter.Tendsto (fun M : ℕ => x + (M : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop x tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun M : ℕ => (x + (M : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hat
  have h := (((hinv.const_mul (1 / 12 : ℝ)).sub ((hinv.pow 3).const_mul (1 / 360 : ℝ))).add
    ((hinv.pow 5).const_mul (1 / 1260 : ℝ))).sub ((hinv.pow 7).const_mul (1 / 1680 : ℝ))
  simp only [mul_zero, zero_pow (by omega : 3 ≠ 0), zero_pow (by omega : 5 ≠ 0),
    zero_pow (by omega : 7 ≠ 0), sub_self, add_zero] at h
  refine h.congr (fun M => ?_)
  have hpos : 0 < x + (M : ℝ) := by positivity
  dsimp [phiLo, Function.comp_apply]
  field_simp [hpos.ne']

private lemma phiHi_shift_tendsto {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun M : ℕ => phiHi (x + (M : ℝ))) Filter.atTop (nhds 0) := by
  have _ := hx
  have hat : Filter.Tendsto (fun M : ℕ => x + (M : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop x tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun M : ℕ => (x + (M : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hat
  have h := ((hinv.const_mul (1 / 12 : ℝ)).sub ((hinv.pow 3).const_mul (1 / 360 : ℝ))).add
    ((hinv.pow 5).const_mul (1 / 1260 : ℝ))
  simp only [mul_zero, zero_pow (by omega : 3 ≠ 0), zero_pow (by omega : 5 ≠ 0),
    sub_self, add_zero] at h
  refine h.congr (fun M => ?_)
  have hpos : 0 < x + (M : ℝ) := by positivity
  dsimp [phiHi, Function.comp_apply]
  field_simp [hpos.ne']

private lemma prop5_log_bounds_real {x : ℝ} (hx : 0 < x) :
    phiLo x < Real.log (stirlingRatioR x) ∧
    Real.log (stirlingRatioR x) < phiHi x := by
  constructor
  · let u : ℕ → ℝ := fun M => Real.log (stirlingRatioR (x + (M : ℝ))) - phiLo (x + (M : ℝ))
    have hdec : ∀ M : ℕ, u (M + 1) < u M := fun M => by
      have hxm : 0 < x + (M : ℝ) := by positivity
      have h := (prop4_bounds_real hxm).2.1
      dsimp [u]
      push_cast
      rw [show x + ((M : ℝ) + 1) = (x + (M : ℝ)) + 1 by ring]
      linarith
    have hanti : StrictAnti u := strictAnti_nat_of_succ_lt hdec
    have htend : Filter.Tendsto u Filter.atTop (nhds 0) := by
      simpa [u] using (log_stirlingRatioR_shift_tendsto hx).sub (phiLo_shift_tendsto hx)
    have hu1 : 0 ≤ u 1 := le_of_tendsto htend (by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      exact hanti.antitone hM)
    have hu0 : u 1 < u 0 := hdec 0
    have hpos : 0 < u 0 := by linarith
    dsimp [u] at hpos
    simpa using hpos
  · let v : ℕ → ℝ := fun M => phiHi (x + (M : ℝ)) - Real.log (stirlingRatioR (x + (M : ℝ)))
    have hdec : ∀ M : ℕ, v (M + 1) < v M := fun M => by
      have hxm : 0 < x + (M : ℝ) := by positivity
      have h := (prop4_bounds_real hxm).2.2
      dsimp [v]
      push_cast
      rw [show x + ((M : ℝ) + 1) = (x + (M : ℝ)) + 1 by ring]
      linarith
    have hanti : StrictAnti v := strictAnti_nat_of_succ_lt hdec
    have htend : Filter.Tendsto v Filter.atTop (nhds 0) := by
      simpa [v] using (phiHi_shift_tendsto hx).sub (log_stirlingRatioR_shift_tendsto hx)
    have hv1 : 0 ≤ v 1 := le_of_tendsto htend (by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      exact hanti.antitone hM)
    have hv0 : v 1 < v 0 := hdec 0
    have hpos : 0 < v 0 := by linarith
    dsimp [v] at hpos
    simpa using hpos

private lemma ramanujanGammaG_lower {x : ℝ} (hx1 : 1 ≤ x) :
    8 * x ^ 3 + 4 * x ^ 2 + x + 1 / 30 - 11 / (240 * x) + 19 / (840 * x ^ 2) <
      ramanujanGammaG x := by
  have hx : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  set u : ℝ := x - 1
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hxu : x = u + 1 := by dsimp [u]; ring
  set Glo : ℝ := 8 * x ^ 3 + 4 * x ^ 2 + x + 1 / 30 - 11 / (240 * x) + 19 / (840 * x ^ 2)
  have hGlo_pos : 0 < Glo := by
    have : Glo = (13440 * u ^ 5 + 73920 * u ^ 4 + 162960 * u ^ 3 +
        179816 * u ^ 2 + 99155 * u + 21857) / (1680 * (u + 1) ^ 2) := by
      dsimp [Glo]; rw [hxu]; field_simp [(show u + 1 ≠ 0 by linarith)]; ring
    rw [this]; positivity
  set z : ℝ := Glo / (8 * x ^ 3) - 1
  have hz_eq : z = (6720 * u ^ 4 + 28560 * u ^ 3 + 45416 * u ^ 2 + 31955 * u + 8417) /
      (13440 * (u + 1) ^ 5) := by
    dsimp [z, Glo]; rw [hxu]; field_simp [(show u + 1 ≠ 0 by linarith)]; ring
  have hz_pos : 0 < z := by rw [hz_eq]; positivity
  set s : ℝ := z / (2 + z)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs1 : s < 1 := by
    dsimp [s]
    rw [div_lt_one (by linarith)]
    linarith
  have hs_rat : (1 + s) / (1 - s) = Glo / (8 * x ^ 3) := by
    have h2z : 2 + z ≠ 0 := by linarith
    have : (1 + s) / (1 - s) = 1 + z := by
      dsimp [s]
      have h1ms' : 1 - z / (2 + z) = 2 / (2 + z) := by field_simp [h2z]; ring
      rw [h1ms']
      field_simp [h2z]
      ring
    rw [this]; dsimp [z]; ring
  have hlog_ub := log_ratio_upper_series_5 hs0 hs1
  rw [hs_rat] at hlog_ub
  set wx : ℝ := 1 / (2 * x + 1)
  have hshift1 := (prop4_bounds_real hx).1
  have hshift2 := (prop5_log_bounds_real hx1_pos).1
  have hlog_sr_lb : phiLo (x + 1) +
      (x + 1 / 2) * (2 * (wx + wx ^ 3 / 3 + wx ^ 5 / 5 + wx ^ 7 / 7 + wx ^ 9 / 9)) - 1 <
      Real.log (stirlingRatioR x) := by
    dsimp [wx]; linarith
  set Lshift : ℝ := 6 * (phiLo (x + 1) +
    (x + 1 / 2) * (2 * (wx + wx ^ 3 / 3 + wx ^ 5 / 5 + wx ^ 7 / 7 + wx ^ 9 / 9)) - 1)
  have hs_explicit : s = (6720 * u ^ 4 + 28560 * u ^ 3 + 45416 * u ^ 2 + 31955 * u + 8417) /
      (26880 * u ^ 5 + 141120 * u ^ 4 + 297360 * u ^ 3 + 314216 * u ^ 2 + 166355 * u + 35297) := by
    dsimp [s]; rw [hz_eq]
    have h1 : (u + 1) ≠ 0 := by linarith
    have h2 : (26880 * u ^ 5 + 141120 * u ^ 4 + 297360 * u ^ 3 + 314216 * u ^ 2 + 166355 * u + 35297) ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  have h1ms2_explicit : 1 - s ^ 2 =
      53760 * (u + 1) ^ 5 *
        (13440 * u ^ 5 + 73920 * u ^ 4 + 162960 * u ^ 3 + 179816 * u ^ 2 + 99155 * u + 21857) /
      (26880 * u ^ 5 + 141120 * u ^ 4 + 297360 * u ^ 3 + 314216 * u ^ 2 + 166355 * u + 35297) ^ 2 := by
    rw [hs_explicit]
    have hden : (26880 * u ^ 5 + 141120 * u ^ 4 + 297360 * u ^ 3 + 314216 * u ^ 2 + 166355 * u + 35297) ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hpoly : Lshift - 2 * (s + s ^ 3 / 3 + s ^ 5 / (5 * (1 - s ^ 2))) =
      (
          336788740388369203200000 * u ^ 35 + 22366514458903141416960000 * u ^ 34 +
          650722622644272129638400000 * u ^ 33 + 11522853302789986226012160000 * u ^ 32 +
          142359762576360755800571904000 * u ^ 31 + 1321844688047263059806257152000 * u ^ 30 +
          9662441806465632567463772160000 * u ^ 29 + 57378408436763651555220416102400 * u ^ 28 +
          283086562892572752517674722918400 * u ^ 27 + 1179885785374219192813766678937600 * u ^ 26 +
          4207522120561314634429643247058944 * u ^ 25 + 12964369647187958544303231036555264 * u ^ 24 +
          34781991089506961549041264341811200 * u ^ 23 + 81742468157366583162999244416024576 * u ^ 22 +
          169066286623313769544195412771438592 * u ^ 21 + 308829421500617575527269524681003008 * u ^ 20 +
          499513209652542357323423704512466944 * u ^ 19 + 716603714590786209132520416816844800 * u ^ 18 +
          912646697668184954022949391670521856 * u ^ 17 + 1031976563189786035476698846751094272 * u ^ 16 +
          1035373667962042213185736660344528384 * u ^ 15 + 920350593150810677499500101031539200 * u ^ 14 +
          723156932359174364189404640834113920 * u ^ 13 + 500622961657335631206159904199128080 * u ^ 12 +
          304004523335930778373826344979691600 * u ^ 11 + 161010311718065164382280715051715328 * u ^ 10 +
          73829301016610978067652295526124128 * u ^ 9 + 29032542355053668110016959341056400 * u ^ 8 +
          9671284816779932188771906402480272 * u ^ 7 + 2685358869847560981733127324692704 * u ^ 6 +
          608093931136864463494682065726272 * u ^ 5 + 108932446313239712298468793428864 * u ^ 4 +
          14759528153477084160755455322880 * u ^ 3 + 1408036789331935362653078678016 * u ^ 2 +
          82993664680685095222485100032 * u + 2209445188415221982618878464
      ) /
      (45158400 * (u + 1) ^ 5 * (u + 2) ^ 7 * (2 * u + 3) ^ 8 *
        (13440 * u ^ 5 + 73920 * u ^ 4 + 162960 * u ^ 3 + 179816 * u ^ 2 + 99155 * u + 21857) *
        (26880 * u ^ 5 + 141120 * u ^ 4 + 297360 * u ^ 3 + 314216 * u ^ 2 + 166355 * u + 35297) ^ 3) := by
    rw [h1ms2_explicit, hs_explicit]
    dsimp [Lshift, phiLo, wx]
    rw [hxu]
    have hu1 : u + 1 ≠ 0 := by linarith
    have hu2 : u + 2 ≠ 0 := by linarith
    have h2u3 : 2 * u + 3 ≠ 0 := by linarith
    have hp1 : (13440 * u ^ 5 + 73920 * u ^ 4 + 162960 * u ^ 3 + 179816 * u ^ 2 + 99155 * u + 21857) ≠ 0 := by positivity
    have hp2 : (26880 * u ^ 5 + 141120 * u ^ 4 + 297360 * u ^ 3 + 314216 * u ^ 2 + 166355 * u + 35297) ≠ 0 := by positivity
    field_simp [hu1, hu2, h2u3, hp1, hp2]
    ring
  have hlog_lt : Real.log (Glo / (8 * x ^ 3)) < 6 * Real.log (stirlingRatioR x) := by
    have hp : 0 < Lshift - 2 * (s + s ^ 3 / 3 + s ^ 5 / (5 * (1 - s ^ 2))) := by
      rw [hpoly]; positivity
    have hL : Lshift < 6 * Real.log (stirlingRatioR x) := by
      dsimp [Lshift]; linarith
    linarith
  have h8x3_pos : 0 < 8 * x ^ 3 := by positivity
  have hsr_pos : 0 < stirlingRatioR x := stirlingRatioR_pos hx
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rw [Real.exp_log (div_pos hGlo_pos h8x3_pos),
    mul_comm (6 : ℝ), Real.exp_mul, Real.exp_log hsr_pos] at hexp
  have hsr6 : stirlingRatioR x ^ (6 : ℝ) = stirlingRatioR x ^ (6 : ℕ) := by norm_num
  rw [hsr6, div_lt_iff₀ h8x3_pos, mul_comm _ (8 * x ^ 3)] at hexp
  rw [ramanujanGammaG_eq hx]
  exact hexp

private lemma differentiableAt_logGamma {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ logGamma y := by
  have hG_diff : DifferentiableAt ℝ Real.Gamma y :=
    Real.differentiableAt_Gamma (fun m hm => by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith)
  have hG_ne : Real.Gamma y ≠ 0 := (Real.Gamma_pos_of_pos hy).ne'
  exact (Real.differentiableAt_log hG_ne).comp y hG_diff

private lemma hasDerivAt_logGamma {y : ℝ} (hy : 0 < y) :
    HasDerivAt logGamma (psi y) y :=
  (differentiableAt_logGamma hy).hasDerivAt

private lemma psi_add_one {y : ℝ} (hy : 0 < y) :
    psi (y + 1) = psi y + 1 / y := by
  have hd_shift : HasDerivAt (fun z : ℝ => z + 1) (1 + 0) y :=
    (hasDerivAt_id y).add (hasDerivAt_const y (1 : ℝ))
  have hd_outer : HasDerivAt logGamma (psi (y + 1)) (y + 1) :=
    hasDerivAt_logGamma (by linarith : 0 < y + 1)
  have hd1_comp : HasDerivAt (logGamma ∘ fun z : ℝ => z + 1) (psi (y + 1) * (1 + 0)) y :=
    hd_outer.comp y hd_shift
  have hd1 : HasDerivAt (fun z : ℝ => logGamma (z + 1)) (psi (y + 1)) y :=
    hd1_comp.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun z : ℝ => Real.log z + logGamma z) (1 / y + psi y) y :=
    ((Real.hasDerivAt_log hy.ne').add (hasDerivAt_logGamma hy)).congr_deriv (by rw [one_div])
  have heq : (fun z : ℝ => logGamma (z + 1)) =ᶠ[nhds y]
      (fun z : ℝ => Real.log z + logGamma z) := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    have hz' : 0 < z := hz
    dsimp [logGamma]
    rw [Real.Gamma_add_one hz'.ne',
      Real.log_mul hz'.ne' (Real.Gamma_pos_of_pos hz').ne']
  have hd1' : HasDerivAt (fun z : ℝ => logGamma (z + 1)) (1 / y + psi y) y :=
    hd2.congr_of_eventuallyEq heq
  linarith [hd1.unique hd1']

private lemma psi_sub_log_bounds {z : ℝ} (hz : 0 < z) :
    0 ≤ psi (z + 1) - Real.log z ∧ psi (z + 1) - Real.log z ≤ 1 / z := by
  have hz1 : 0 < z + 1 := by linarith
  have hslope_eq : ∀ u : ℝ, 0 < u → slope logGamma u (u + 1) = Real.log u := by
    intro u hu
    rw [slope_def_field]
    dsimp [logGamma]
    rw [Real.Gamma_add_one hu.ne', Real.log_mul hu.ne' (Real.Gamma_pos_of_pos hu).ne']
    ring
  have hlo : slope logGamma z (z + 1) ≤ psi (z + 1) :=
    Real.convexOn_log_Gamma.slope_le_deriv
      (show z ∈ Set.Ioi (0 : ℝ) from hz)
      (show z + 1 ∈ Set.Ioi (0 : ℝ) from hz1)
      (by linarith)
      (differentiableAt_logGamma hz1)
  have hhi : psi (z + 1) ≤ slope logGamma (z + 1) (z + 2) :=
    Real.convexOn_log_Gamma.deriv_le_slope
      (show z + 1 ∈ Set.Ioi (0 : ℝ) from hz1)
      (show (0 : ℝ) < z + 2 by linarith)
      (by linarith)
      (differentiableAt_logGamma hz1)
  rw [hslope_eq z hz] at hlo
  rw [show z + 2 = (z + 1) + 1 by ring, hslope_eq (z + 1) hz1] at hhi
  constructor
  · linarith
  · have hlog_ub : Real.log (z + 1) - Real.log z ≤ 1 / z := by
      rw [← Real.log_div hz1.ne' hz.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hz1 hz)
      have heq : (z + 1) / z - 1 = 1 / z := by field_simp [hz.ne']; ring
      linarith
    linarith

private lemma psi_sub_log_shift_tendsto {y : ℝ} (hy : 0 < y) :
    Filter.Tendsto (fun M : ℕ => psi (y + (M : ℝ) + 1) - Real.log (y + (M : ℝ)))
      Filter.atTop (nhds 0) := by
  have _ := hy
  have hat : Filter.Tendsto (fun M : ℕ => y + (M : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop y tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun M : ℕ => 1 / (y + (M : ℝ))) Filter.atTop (nhds 0) := by
    refine (tendsto_inv_atTop_zero.comp hat).congr (fun M => ?_)
    dsimp [Function.comp_apply]
    rw [one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 0] with M _
    exact (psi_sub_log_bounds (by positivity : 0 < y + (M : ℝ))).1
  · filter_upwards [Filter.eventually_ge_atTop 0] with M _
    exact (psi_sub_log_bounds (by positivity : 0 < y + (M : ℝ))).2

private lemma psiLo_shift_tendsto {y : ℝ} (hy : 0 < y) :
    Filter.Tendsto (fun M : ℕ => psiLo (y + (M : ℝ))) Filter.atTop (nhds 0) := by
  have _ := hy
  have hat : Filter.Tendsto (fun M : ℕ => y + (M : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop y tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun M : ℕ => (y + (M : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hat
  have h := (((hinv.const_mul (1 / 2 : ℝ)).sub ((hinv.pow 2).const_mul (1 / 12 : ℝ))).add
    ((hinv.pow 4).const_mul (1 / 120 : ℝ))).sub ((hinv.pow 6).const_mul (1 / 252 : ℝ))
  simp only [mul_zero, zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 4 ≠ 0),
    zero_pow (by omega : 6 ≠ 0), sub_self, add_zero] at h
  refine h.congr (fun M => ?_)
  have hpos : 0 < y + (M : ℝ) := by positivity
  dsimp [psiLo, Function.comp_apply]
  field_simp [hpos.ne']

private lemma psi_step_lower {y : ℝ} (hy : 0 < y) :
    psiLo y - psiLo (y + 1) <
      (psi (y + 1) - Real.log y) - (psi (y + 2) - Real.log (y + 1)) := by
  have hy1 : 0 < y + 1 := by linarith
  have h2y1 : 0 < 2 * y + 1 := by linarith
  have hstep : (psi (y + 1) - Real.log y) - (psi (y + 2) - Real.log (y + 1)) =
      Real.log ((y + 1) / y) - 1 / (y + 1) := by
    rw [show y + 2 = (y + 1) + 1 by ring, psi_add_one hy1,
      Real.log_div hy1.ne' hy.ne']
    ring
  rw [hstep]
  set w : ℝ := 1 / (2 * y + 1)
  have hw0 : 0 < w := by dsimp [w]; positivity
  have hw1 : w < 1 := by dsimp [w]; rw [div_lt_one h2y1]; linarith
  have hrat : (1 + w) / (1 - w) = (y + 1) / y := by
    dsimp [w]
    have h1mw : 1 - 1 / (2 * y + 1) ≠ 0 := by
      have : 1 - 1 / (2 * y + 1) = 2 * y / (2 * y + 1) := by field_simp [h2y1.ne']; ring
      rw [this]; positivity
    field_simp [h2y1.ne', hy.ne', h1mw]
    ring
  have hser := log_ratio_lower_series_7 hw0 hw1
  rw [hrat] at hser
  have halg : (2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / 7) - 1 / (y + 1)) -
      (psiLo y - psiLo (y + 1)) =
      (10612 * y ^ 10 + 53060 * y ^ 9 + 119322 * y ^ 8 + 158928 * y ^ 7 +
        138774 * y ^ 6 + 82926 * y ^ 5 + 34317 * y ^ 4 + 9720 * y ^ 3 +
        1809 * y ^ 2 + 200 * y + 10) /
      (2520 * y ^ 6 * (y + 1) ^ 6 * (2 * y + 1) ^ 7) := by
    dsimp [psiLo, w]
    field_simp [hy.ne', hy1.ne', h2y1.ne']
    ring
  have hpos : 0 < (2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / 7) - 1 / (y + 1)) -
      (psiLo y - psiLo (y + 1)) := by
    rw [halg]; positivity
  linarith

private lemma psi_lower_bound {y : ℝ} (hy : 0 < y) :
    psiLo y < psi (y + 1) - Real.log y := by
  let u : ℕ → ℝ := fun M =>
    (psi (y + (M : ℝ) + 1) - Real.log (y + (M : ℝ))) - psiLo (y + (M : ℝ))
  have hdec : ∀ M : ℕ, u (M + 1) < u M := fun M => by
    have hym : 0 < y + (M : ℝ) := by positivity
    have h := psi_step_lower hym
    dsimp [u]
    push_cast
    rw [show y + ((M : ℝ) + 1) + 1 = (y + (M : ℝ)) + 2 by ring,
      show y + ((M : ℝ) + 1) = (y + (M : ℝ)) + 1 by ring]
    linarith
  have hanti : StrictAnti u := strictAnti_nat_of_succ_lt hdec
  have htend : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa [u] using (psi_sub_log_shift_tendsto hy).sub (psiLo_shift_tendsto hy)
  have hu1 : 0 ≤ u 1 := le_of_tendsto htend (by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    exact hanti.antitone hM)
  have hu0 : u 1 < u 0 := hdec 0
  have hpos : 0 < u 0 := by linarith
  dsimp [u] at hpos
  simpa using hpos

private lemma hasDerivAt_ramanujanGammaH {x : ℝ} (hx : 0 < x) :
    HasDerivAt ramanujanGammaH
      (6 * ramanujanGammaG x * (psi (1 + x) - Real.log x) - (24 * x ^ 2 + 8 * x + 1)) x := by
  let E : ℝ → ℝ := fun z =>
    6 * (z - z * Real.log z + logGamma (1 + z) - Real.log (Real.sqrt Real.pi))
  have hd_z : HasDerivAt (fun z : ℝ => z - z * Real.log z) (-Real.log x) x := by
    have h := (hasDerivAt_id x).sub (Real.hasDerivAt_mul_log hx.ne')
    exact h.congr_deriv (by ring)
  have hd_1z : HasDerivAt (fun z : ℝ => 1 + z) (0 + 1) x :=
    (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
  have hd_lg_outer : HasDerivAt logGamma (psi (1 + x)) (1 + x) :=
    hasDerivAt_logGamma (by linarith : 0 < 1 + x)
  have hd_lg_comp : HasDerivAt (logGamma ∘ fun z : ℝ => 1 + z) (psi (1 + x) * (0 + 1)) x :=
    hd_lg_outer.comp x hd_1z
  have hd_lg : HasDerivAt (fun z : ℝ => logGamma (1 + z)) (psi (1 + x)) x :=
    hd_lg_comp.congr_deriv (by ring)
  have hd_E : HasDerivAt E (6 * (psi (1 + x) - Real.log x)) x := by
    have h := ((hd_z.add hd_lg).sub_const (Real.log (Real.sqrt Real.pi))).const_mul 6
    exact h.congr_deriv (by ring)
  have hexp_eq : ∀ z : ℝ, 0 < z → Real.exp (E z) = ramanujanGammaG z := by
    intro z hz
    dsimp [E, ramanujanGammaG, logGamma]
    have hpi_sqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hG_pos : 0 < Real.Gamma (1 + z) := Real.Gamma_pos_of_pos (by linarith)
    have hex_pos : 0 < Real.exp 1 / z := div_pos (Real.exp_pos 1) hz
    rw [mul_comm (6 : ℝ), Real.exp_mul]
    have h6 : ∀ a : ℝ, a ^ (6 : ℝ) = a ^ (6 : ℕ) := fun a => by norm_num
    rw [h6]
    congr 1
    rw [Real.exp_sub, Real.exp_add,
      Real.exp_log hG_pos, Real.exp_log hpi_sqrt_pos,
      Real.rpow_def_of_pos hex_pos z,
      Real.log_div (Real.exp_pos 1).ne' hz.ne', Real.log_exp]
    have hlin : z - z * Real.log z = (1 - Real.log z) * z := by ring
    rw [hlin]
  have hd_exp : HasDerivAt (fun z : ℝ => Real.exp (E z))
      (6 * ramanujanGammaG x * (psi (1 + x) - Real.log x)) x := by
    have h := hd_E.exp
    rw [hexp_eq x hx] at h
    exact h.congr_deriv (by ring)
  have hd_G : HasDerivAt ramanujanGammaG
      (6 * ramanujanGammaG x * (psi (1 + x) - Real.log x)) x := by
    refine hd_exp.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (hexp_eq z hz).symm
  have hd_poly : HasDerivAt (fun z : ℝ => 8 * z ^ (3 : ℕ) + 4 * z ^ (2 : ℕ) + z)
      (24 * x ^ 2 + 8 * x + 1) x := by
    have h := (((hasDerivAt_pow 3 x).const_mul 8).add
      ((hasDerivAt_pow 2 x).const_mul 4)).add (hasDerivAt_id x)
    exact h.congr_deriv (by ring)
  exact hd_G.sub hd_poly

private lemma deriv_ramanujanGammaH_pos {x : ℝ} (hx1 : 1 ≤ x) :
    0 < 6 * ramanujanGammaG x * (psi (1 + x) - Real.log x) - (24 * x ^ 2 + 8 * x + 1) := by
  have hx : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have hx2_pos : 0 < x + 2 := by linarith
  set u : ℝ := x - 1
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hxu : x = u + 1 := by dsimp [u]; ring
  have hpsi_shift : psi (1 + x) - Real.log x =
      (psi ((x + 2) + 1) - Real.log (x + 2)) + Real.log ((x + 2) / x) -
        1 / (x + 1) - 1 / (x + 2) := by
    have hp1 := psi_add_one hx1_pos
    have hp2 := psi_add_one hx2_pos
    rw [show (x + 1) + 1 = x + 2 by ring] at hp1
    rw [show 1 + x = x + 1 by ring, Real.log_div hx2_pos.ne' hx.ne']
    linarith
  set t : ℝ := 1 / (x + 1)
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one hx1_pos]; linarith
  have htrat : (1 + t) / (1 - t) = (x + 2) / x := by
    dsimp [t]
    have h1mt : 1 - 1 / (x + 1) ≠ 0 := by
      have : 1 - 1 / (x + 1) = x / (x + 1) := by field_simp [hx1_pos.ne']; ring
      rw [this]; positivity
    field_simp [hx1_pos.ne', hx.ne', h1mt]
    ring
  have hlog_t := log_ratio_lower_series_11 ht0 ht1
  rw [htrat] at hlog_t
  have hpsi_lo := psi_lower_bound hx2_pos
  set Drat : ℝ := psiLo (x + 2) +
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11) -
    1 / (x + 1) - 1 / (x + 2)
  have hD_lt : Drat < psi (1 + x) - Real.log x := by
    dsimp [Drat]; linarith
  set Glo : ℝ := 8 * x ^ 3 + 4 * x ^ 2 + x + 1 / 30 - 11 / (240 * x) + 19 / (840 * x ^ 2)
  have hGlo_lt : Glo < ramanujanGammaG x := ramanujanGammaG_lower hx1
  have hGlo_pos : 0 < Glo := by
    have : Glo = (13440 * u ^ 5 + 73920 * u ^ 4 + 162960 * u ^ 3 +
        179816 * u ^ 2 + 99155 * u + 21857) / (1680 * (u + 1) ^ 2) := by
      dsimp [Glo]; rw [hxu]; field_simp [(show u + 1 ≠ 0 by linarith)]; ring
    rw [this]; positivity
  have hpoly : 6 * Glo * Drat - (24 * x ^ 2 + 8 * x + 1) =
      (355740 * u ^ 17 + 13843830 * u ^ 16 + 251301666 * u ^ 15 +
        2821150101 * u ^ 14 + 21907011203 * u ^ 13 + 124682524813 * u ^ 12 +
        537488779197 * u ^ 11 + 1787876745726 * u ^ 10 + 4630103157372 * u ^ 9 +
        9347830033752 * u ^ 8 + 14628198339616 * u ^ 7 + 17501290107968 * u ^ 6 +
        15626710967568 * u ^ 5 + 10009136035600 * u ^ 4 + 4310428575872 * u ^ 3 +
        1120413467520 * u ^ 2 + 149601665648 * u + 10793841520) /
      (7761600 * (u + 1) ^ 2 * (u + 2) ^ 11 * (u + 3) ^ 6) := by
    dsimp [Glo, Drat, psiLo, t]
    rw [hxu]
    have hu1 : u + 1 ≠ 0 := by linarith
    have hu2 : u + 2 ≠ 0 := by linarith
    have hu3 : u + 3 ≠ 0 := by linarith
    field_simp [hu1, hu2, hu3]
    ring
  have hprod_pos : 24 * x ^ 2 + 8 * x + 1 < 6 * Glo * Drat := by
    have hp : 0 < 6 * Glo * Drat - (24 * x ^ 2 + 8 * x + 1) := by
      rw [hpoly]; positivity
    linarith
  have hDrat_pos : 0 < Drat := by
    have h6Glo : 0 < 6 * Glo := by positivity
    have h6GD : 0 < 6 * Glo * Drat := lt_trans (by positivity : 0 < 24 * x ^ 2 + 8 * x + 1) hprod_pos
    exact pos_of_mul_pos_right h6GD h6Glo.le
  have hmul1 : 6 * Glo * Drat < 6 * ramanujanGammaG x * Drat :=
    mul_lt_mul_of_pos_right (by linarith) hDrat_pos
  have hG_pos : 0 < 6 * ramanujanGammaG x := by
    have := ramanujanGammaG_pos hx
    positivity
  have hmul2 : 6 * ramanujanGammaG x * Drat < 6 * ramanujanGammaG x * (psi (1 + x) - Real.log x) :=
    mul_lt_mul_of_pos_left hD_lt hG_pos
  linarith

private lemma strictMonoOn_ramanujanGammaH_Ici :
    StrictMonoOn ramanujanGammaH (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    exact (hasDerivAt_ramanujanGammaH hx_pos).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 ≤ x := le_of_lt hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    rw [(hasDerivAt_ramanujanGammaH hx_pos).deriv]
    exact deriv_ramanujanGammaH_pos hx1

private lemma ramanujanGammaH_one :
    ramanujanGammaH 1 = Real.exp 6 / Real.pi ^ (3 : ℕ) - 13 := by
  dsimp [ramanujanGammaH]
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [div_one, Real.rpow_one, show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial, Nat.factorial_one, Nat.cast_one, mul_one,
    div_pow]
  have hsq : Real.sqrt Real.pi ^ (6 : ℕ) = Real.pi ^ (3 : ℕ) := by
    calc Real.sqrt Real.pi ^ (6 : ℕ)
        = (Real.sqrt Real.pi ^ 2) ^ 3 := by ring
      _ = Real.pi ^ (3 : ℕ) := by rw [Real.sq_sqrt hpi_pos.le]
  have hexp6 : Real.exp 1 ^ (6 : ℕ) = Real.exp 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hsq, hexp6]
  norm_num

private lemma exp_upper_rat {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.exp r <
      1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 +
        r ^ 6 / (720 * (1 - r)) := by
  let U : ℝ → ℝ := fun t =>
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
      t ^ 6 / (720 * (1 - t))
  let G : ℝ → ℝ := fun t => U t * Real.exp (-t)
  have hdG : ∀ t ∈ Set.Icc 0 r,
      HasDerivAt G (t ^ 6 * (6 - 5 * t) / (720 * (1 - t) ^ 2) * Real.exp (-t)) t := by
    intro t ⟨ht0, htr⟩
    have ht1 : t < 1 := lt_of_le_of_lt htr hr1
    have h1mt : 0 < 1 - t := by linarith
    have hd_den : HasDerivAt (fun u : ℝ => 720 * (1 - u)) (720 * (-1)) t :=
      ((hasDerivAt_id t).const_sub 1).const_mul 720
    have hd_rat : HasDerivAt (fun u : ℝ => u ^ 6 / (720 * (1 - u)))
        ((6 * t ^ 5 * (720 * (1 - t)) - t ^ 6 * (720 * (-1))) / (720 * (1 - t)) ^ 2) t :=
      (hasDerivAt_pow 6 t).div hd_den (by positivity)
    have hdU := ((((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 4 t).div_const 24)).add ((hasDerivAt_pow 5 t).div_const 120)).add hd_rat
    have hdE : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).neg.exp
    refine (hdU.mul hdE).congr_deriv ?_
    dsimp [U]
    field_simp [h1mt.ne']
    ring
  have hsm : StrictMonoOn G (Set.Icc 0 r) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      (fun t ht => (hdG t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hdG t ⟨ht.1.le, ht.2.le⟩).deriv]
        have ht1 : t < 1 := lt_of_lt_of_le ht.2 (le_of_lt hr1)
        have h1mt : 0 < 1 - t := by linarith
        have h65 : 0 < 6 - 5 * t := by linarith
        have htpos : 0 < t := ht.1
        have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
        positivity)
  have h0r : G 0 < G r := hsm ⟨le_rfl, hr0.le⟩ ⟨hr0.le, le_rfl⟩ hr0
  have hG0 : G 0 = 1 := by dsimp [G, U]; norm_num
  rw [hG0] at h0r
  dsimp [G] at h0r
  have hm := mul_lt_mul_of_pos_right h0r (Real.exp_pos r)
  rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hm
  exact hm

private lemma ramanujanGammaH_bounds_ge_3 {x : ℝ} (hx3 : 3 ≤ x) :
    1 - 11 / (8 * x) + 79 / (112 * x ^ 2) < 30 * ramanujanGammaH x ∧
    30 * ramanujanGammaH x <
      1 - 11 / (8 * x) + 79 / (112 * x ^ 2) + 20 / (33 * x ^ 3) := by
  have hx : 0 < x := by linarith
  have hlog := prop5_log_bounds_real hx
  have hsr_pos : 0 < stirlingRatioR x := stirlingRatioR_pos hx
  have hsr6_eq : stirlingRatioR x ^ 6 = Real.exp (6 * Real.log (stirlingRatioR x)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hsr_pos]
    norm_num
  set m : ℝ := x - 3
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have hxm : x = m + 3 := by dsimp [m]; ring
  have hH_eq : ramanujanGammaH x = 8 * x ^ 3 * stirlingRatioR x ^ 6 - (8 * x ^ 3 + 4 * x ^ 2 + x) := by
    change ramanujanGammaG x - (8 * x ^ 3 + 4 * x ^ 2 + x) = _
    rw [ramanujanGammaG_eq hx]
  rw [hH_eq]
  constructor
  · set q : ℝ := 1 / (2 * x) - 1 / (60 * x ^ 3) + 1 / (210 * x ^ 5) - 1 / (280 * x ^ 7)
    set q0 : ℝ := 1 / (2 * x) - 1 / (60 * x ^ 3)
    have hq_eq : 6 * phiLo x = q := by dsimp [phiLo, q]; ring
    have hexp_lt : Real.exp q < stirlingRatioR x ^ 6 := by
      rw [hsr6_eq, ← hq_eq]
      exact Real.exp_lt_exp.mpr (by linarith [hlog.1])
    have hq0_pos : 0 < q0 := by
      have : q0 = (30 * x ^ 2 - 1) / (60 * x ^ 3) := by dsimp [q0]; field_simp [hx.ne']; ring
      rw [this]
      exact div_pos (by nlinarith) (by positivity)
    have hq0_le_q : q0 ≤ q := by
      have : q - q0 = (4 * x ^ 2 - 3) / (840 * x ^ 7) := by
        dsimp [q, q0]; field_simp [hx.ne']; ring
      have hpos : 0 < q - q0 := by rw [this]; exact div_pos (by nlinarith) (by positivity)
      linarith
    have hq_pos : 0 < q := lt_of_lt_of_le hq0_pos hq0_le_q
    have hsum_le : 1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24 + q ^ 5 / 120 ≤ Real.exp q := by
      have hs := Real.sum_le_exp_of_nonneg hq_pos.le 6
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have hmid_le : 1 + q + q ^ 2 / 2 + q0 ^ 3 / 6 + q0 ^ 4 / 24 + q0 ^ 5 / 120 ≤
        1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24 + q ^ 5 / 120 := by
      have h3 : q0 ^ 3 ≤ q ^ 3 := by gcongr
      have h4 : q0 ^ 4 ≤ q ^ 4 := by gcongr
      have h5 : q0 ^ 5 ≤ q ^ 5 := by gcongr
      linarith
    set Tlo : ℝ := 1 + 1 / (2 * x) + 1 / (8 * x ^ 2) + 1 / (240 * x ^ 3) -
      11 / (1920 * x ^ 4) + 79 / (26880 * x ^ 5)
    have hpoly : (1 + q + q ^ 2 / 2 + q0 ^ 3 / 6 + q0 ^ 4 / 24 + q0 ^ 5 / 120) - Tlo =
        (9933840000 * m ^ 9 + 252003150000 * m ^ 8 + 2821063140000 * m ^ 7 +
          18267490962000 * m ^ 6 + 75278217852000 * m ^ 5 + 204263107389000 * m ^ 4 +
          363798960782700 * m ^ 3 + 408208145755650 * m ^ 2 + 259994743929000 * m +
          70777382098001) / (4572288000000 * x ^ 15) := by
      dsimp [q, q0, Tlo]
      field_simp [hx.ne']
      rw [hxm]
      ring
    have hTlo_lt : Tlo < stirlingRatioR x ^ 6 := by
      have hp : 0 < (1 + q + q ^ 2 / 2 + q0 ^ 3 / 6 + q0 ^ 4 / 24 + q0 ^ 5 / 120) - Tlo := by
        rw [hpoly]; positivity
      linarith
    have hm240 : 240 * x ^ 3 * Tlo < 240 * x ^ 3 * stirlingRatioR x ^ 6 :=
      mul_lt_mul_of_pos_left hTlo_lt (by positivity)
    have h240_eq : 240 * x ^ 3 * Tlo =
        240 * x ^ 3 + 120 * x ^ 2 + 30 * x + 1 - 11 / (8 * x) + 79 / (112 * x ^ 2) := by
      dsimp [Tlo]; field_simp [hx.ne']; ring
    linarith
  · set r : ℝ := 1 / (2 * x) - 1 / (60 * x ^ 3) + 1 / (210 * x ^ 5)
    set rub : ℝ := 1 / (2 * x) - 13 / (840 * x ^ 3)
    have hr_eq : 6 * phiHi x = r := by dsimp [phiHi, r]; ring
    have hlt_exp : stirlingRatioR x ^ 6 < Real.exp r := by
      rw [hsr6_eq, ← hr_eq]
      exact Real.exp_lt_exp.mpr (by linarith [hlog.2])
    have hr_pos : 0 < r := by
      have : r = (210 * x ^ 4 - 7 * x ^ 2 + 2) / (420 * x ^ 5) := by
        dsimp [r]; field_simp [hx.ne']; ring
      rw [this]
      have hnum_pos : 0 < 210 * x ^ 4 - 7 * x ^ 2 + 2 := by
        rw [hxm]
        have hexp : 210 * (m + 3) ^ 4 - 7 * (m + 3) ^ 2 + 2 =
            210 * m ^ 4 + 2520 * m ^ 3 + 11333 * m ^ 2 + 22638 * m + 16949 := by ring
        rw [hexp]; positivity
      exact div_pos hnum_pos (by positivity)
    have hr_lt_half : r < 1 / (2 * x) := by
      have : 1 / (2 * x) - r = (7 * x ^ 2 - 2) / (420 * x ^ 5) := by
        dsimp [r]; field_simp [hx.ne']; ring
      have hp : 0 < 1 / (2 * x) - r := by rw [this]; exact div_pos (by nlinarith) (by positivity)
      linarith
    have hhalf_le : 1 / (2 * x) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hr1 : r < 1 := by linarith
    have hexp_ub := exp_upper_rat hr_pos hr1
    have hr_le_rub : r ≤ rub := by
      have : rub - r = (x ^ 2 - 4) / (840 * x ^ 5) := by
        dsimp [r, rub]; field_simp [hx.ne']; ring
      have hp : 0 < rub - r := by rw [this]; exact div_pos (by nlinarith) (by positivity)
      linarith
    have hinv_r : 1 / (1 - r) ≤ 6 / 5 := by
      have h1mr : 5 / 6 ≤ 1 - r := by linarith
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hmid_ub : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 +
        r ^ 6 / (720 * (1 - r)) ≤
        1 + r + r ^ 2 / 2 + r ^ 3 / 6 + rub ^ 4 / 24 + (1 / (2 * x)) ^ 5 / 120 +
          (6 / 5 : ℝ) * (1 / (2 * x)) ^ 6 / 720 := by
      have h4 : r ^ 4 ≤ rub ^ 4 := by gcongr
      have h5 : r ^ 5 ≤ (1 / (2 * x)) ^ 5 := by gcongr
      have h6a : r ^ 6 ≤ (1 / (2 * x)) ^ 6 := by gcongr
      have h6 : r ^ 6 / (720 * (1 - r)) ≤ (6 / 5 : ℝ) * (1 / (2 * x)) ^ 6 / 720 := by
        have h1mr_ne : 1 - r ≠ 0 := by linarith
        have hrew : r ^ 6 / (720 * (1 - r)) = (1 / (1 - r)) * r ^ 6 / 720 := by
          field_simp [h1mr_ne]
        rw [hrew]
        have hm1 : (1 / (1 - r)) * r ^ 6 ≤ (6 / 5 : ℝ) * (1 / (2 * x)) ^ 6 :=
          mul_le_mul hinv_r h6a (by positivity) (by norm_num)
        linarith
      linarith
    set Thi : ℝ := 1 + 1 / (2 * x) + 1 / (8 * x ^ 2) + 1 / (240 * x ^ 3) -
      11 / (1920 * x ^ 4) + 79 / (26880 * x ^ 5) + 1 / (396 * x ^ 6)
    have hpoly : Thi - (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + rub ^ 4 / 24 +
        (1 / (2 * x)) ^ 5 / 120 + (6 / 5 : ℝ) * (1 / (2 * x)) ^ 6 / 720) =
        (39666715200 * m ^ 9 + 983636740800 * m ^ 8 + 10763730079200 * m ^ 7 +
          68131300268640 * m ^ 6 + 274437226998480 * m ^ 5 + 727852127168880 * m ^ 4 +
          1266900263201989 * m ^ 3 + 1388970251801901 * m ^ 2 + 864016952923863 * m +
          229528642858743) / (131438039040000 * x ^ 15) := by
      dsimp [r, rub, Thi]
      field_simp [hx.ne']
      rw [hxm]
      ring
    have hsr_lt_Thi : stirlingRatioR x ^ 6 < Thi := by
      have hp : 0 < Thi - (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + rub ^ 4 / 24 +
          (1 / (2 * x)) ^ 5 / 120 + (6 / 5 : ℝ) * (1 / (2 * x)) ^ 6 / 720) := by
        rw [hpoly]; positivity
      linarith
    have hm240 : 240 * x ^ 3 * stirlingRatioR x ^ 6 < 240 * x ^ 3 * Thi :=
      mul_lt_mul_of_pos_left hsr_lt_Thi (by positivity)
    have h240_eq : 240 * x ^ 3 * Thi =
        240 * x ^ 3 + 120 * x ^ 2 + 30 * x + 1 - 11 / (8 * x) + 79 / (112 * x ^ 2) +
          20 / (33 * x ^ 3) := by
      dsimp [Thi]; field_simp [hx.ne']; ring
    linarith

private lemma tendsto_ramanujanGammaH_atTop :
    Filter.Tendsto ramanujanGammaH Filter.atTop (nhds (1 / 30)) := by
  have hinv : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hlo_num : Filter.Tendsto (fun x : ℝ => 1 - 11 / (8 * x) + 79 / (112 * x ^ 2))
      Filter.atTop (nhds 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (11 / 8 : ℝ))).add
      ((hinv.pow 2).const_mul (79 / 112 : ℝ))
    simp only [mul_zero, zero_pow (by omega : 2 ≠ 0), sub_zero, add_zero] at h
    refine h.congr (fun x => ?_)
    ring
  have hhi_num : Filter.Tendsto
      (fun x : ℝ => 1 - 11 / (8 * x) + 79 / (112 * x ^ 2) + 20 / (33 * x ^ 3))
      Filter.atTop (nhds 1) := by
    have h := hlo_num.add ((hinv.pow 3).const_mul (20 / 33 : ℝ))
    simp only [mul_zero, zero_pow (by omega : 3 ≠ 0), add_zero] at h
    refine h.congr (fun x => ?_)
    ring
  have hlo := hlo_num.div_const (30 : ℝ)
  have hhi := hhi_num.div_const (30 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with x hx3
    have hb := (ramanujanGammaH_bounds_ge_3 hx3).1
    linarith
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with x hx3
    have hb := (ramanujanGammaH_bounds_ge_3 hx3).2
    linarith

private lemma image_ramanujanGammaH_Ioi :
    ramanujanGammaH '' Set.Ioi 1 =
      Set.Ioo (Real.exp 6 / Real.pi ^ (3 : ℕ) - 13) (1 / 30) := by
  rw [← ramanujanGammaH_one]
  have hsm := strictMonoOn_ramanujanGammaH_Ici
  have htend := tendsto_ramanujanGammaH_atTop
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx_pos : 1 < x := hx
    have hlo : ramanujanGammaH 1 < ramanujanGammaH x :=
      hsm (show (1 : ℝ) ≤ 1 from le_rfl) (le_of_lt hx_pos) hx_pos
    have hlt_x1 : ramanujanGammaH x < ramanujanGammaH (x + 1) :=
      hsm (le_of_lt hx_pos) (show (1 : ℝ) ≤ x + 1 by linarith) (by linarith)
    have hle_top : ramanujanGammaH (x + 1) ≤ 1 / 30 := by
      refine ge_of_tendsto htend ?_
      filter_upwards [Filter.eventually_ge_atTop (x + 1)] with z hz
      exact hsm.monotoneOn (show (1 : ℝ) ≤ x + 1 by linarith) (show (1 : ℝ) ≤ z by linarith) hz
    exact ⟨hlo, lt_of_lt_of_le hlt_x1 hle_top⟩
  · rintro ⟨hy_lo, hy_hi⟩
    have hev : ∀ᶠ z : ℝ in Filter.atTop, y < ramanujanGammaH z ∧ 1 < z :=
      (htend.eventually (lt_mem_nhds hy_hi)).and (Filter.eventually_gt_atTop 1)
    rcases hev.exists with ⟨b, hyb, hb1⟩
    have hcont : ContinuousOn ramanujanGammaH (Set.Icc 1 b) := by
      intro z hz
      have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz.1
      exact (hasDerivAt_ramanujanGammaH hz_pos).continuousAt.continuousWithinAt
    have hy_mem : y ∈ Set.Icc (ramanujanGammaH 1) (ramanujanGammaH b) :=
      ⟨hy_lo.le, hyb.le⟩
    rcases intermediate_value_Icc hb1.le hcont hy_mem with ⟨c, hc, hcy⟩
    have hc_ne : c ≠ 1 := by
      intro hce
      rw [hce] at hcy
      linarith
    have hc1 : 1 < c := lt_of_le_of_ne hc.1 (Ne.symm hc_ne)
    exact ⟨c, hc1, hcy⟩

end KaratsubaMonotonicityHelpers

theorem solution :
    StrictMonoOn ramanujanGammaH (Set.Ioi 1) ∧
    ramanujanGammaH 1 = Real.exp 6 / Real.pi ^ (3 : ℕ) - 13 ∧
    ramanujanGammaH '' Set.Ioi 1 =
      Set.Ioo (Real.exp 6 / Real.pi ^ (3 : ℕ) - 13) (1 / 30) := by
  refine ⟨?_, ramanujanGammaH_one, image_ramanujanGammaH_Ioi⟩
  exact strictMonoOn_ramanujanGammaH_Ici.mono Set.Ioi_subset_Ici_self
