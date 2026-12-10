-- Prove2me | solution 1 for RamanujanLostNotebook.PartV.theorem_18_4_1_a
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-10T03:35:44.737524+00:00
-- url     : https://prove2.me/submissions/1e35389a-d91d-43a4-bfe8-e78e07dd8b72

import Definitions.hex_e6.hex_55.Def_RamanujanLostNotebook_PartV_ch18_ch18GammaH

set_option autoImplicit false

open RamanujanLostNotebook.PartV

section HirschhornVillarinoHelpers

private noncomputable def stirlingRatio (k : ℕ) : ℝ :=
  Stirling.stirlingSeq k / Real.sqrt Real.pi

private noncomputable def phiLo (x : ℝ) : ℝ :=
  1 / (12 * x) - 1 / (360 * x ^ 3) + 1 / (1260 * x ^ 5) - 1 / (1680 * x ^ 7)

private noncomputable def phiHi (x : ℝ) : ℝ :=
  1 / (12 * x) - 1 / (360 * x ^ 3) + 1 / (1260 * x ^ 5)

private lemma stirlingRatio_pos {k : ℕ} (hk : 1 ≤ k) : 0 < stirlingRatio k := by
  dsimp [stirlingRatio, Stirling.stirlingSeq]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  positivity

private lemma log_stirlingSeq_eq {k : ℕ} (hk : 1 ≤ k) :
    Real.log (Stirling.stirlingSeq k) =
      Real.log (k.factorial : ℝ) - (1 / 2 : ℝ) * Real.log (2 * (k : ℝ)) -
        (k : ℝ) * Real.log (k : ℝ) + (k : ℝ) := by
  dsimp [Stirling.stirlingSeq]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow_pos : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
  rw [Real.log_div hfac_pos.ne' (mul_ne_zero (Real.sqrt_ne_zero'.mpr h2k_pos) hpow_pos.ne'),
    Real.log_mul (Real.sqrt_ne_zero'.mpr h2k_pos) hpow_pos.ne',
    Real.log_sqrt h2k_pos.le, Real.log_pow,
    Real.log_div hk_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

private lemma log_stirlingRatio_sub {k : ℕ} (hk : 1 ≤ k) :
    Real.log (stirlingRatio k) - Real.log (stirlingRatio (k + 1)) =
      ((k : ℝ) + 1 / 2) * Real.log (1 + 1 / (k : ℝ)) - 1 := by
  have hk1 : 1 ≤ k + 1 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hpi_sqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hs0 : Stirling.stirlingSeq k ≠ 0 := by
    have := stirlingRatio_pos hk
    dsimp [stirlingRatio] at this
    exact fun h => by simp [h] at this
  have hs1 : Stirling.stirlingSeq (k + 1) ≠ 0 := by
    have := stirlingRatio_pos hk1
    dsimp [stirlingRatio] at this
    exact fun h => by simp [h] at this
  dsimp [stirlingRatio]
  rw [Real.log_div hs0 hpi_sqrt, Real.log_div hs1 hpi_sqrt,
    log_stirlingSeq_eq hk, log_stirlingSeq_eq hk1]
  have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hlog_fac : Real.log (((k + 1).factorial : ℕ) : ℝ) =
      Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k.factorial : ℝ) := by
    rw [hfac, Real.log_mul hk1_pos.ne' hfac_pos.ne']
  have hlog_2k : Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log (k : ℝ) :=
    Real.log_mul (by norm_num) hk_pos.ne'
  have hlog_2k1 : Real.log (2 * ((k + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_mul (by norm_num) hk1_pos.ne'
  have hlog_ratio : Real.log (1 + 1 / (k : ℝ)) = Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
    have heq : 1 + 1 / (k : ℝ) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
      push_cast; field_simp [hk_pos.ne']
    rw [heq, Real.log_div hk1_pos.ne' hk_pos.ne']
  rw [hlog_fac, hlog_2k, hlog_2k1, hlog_ratio]
  push_cast
  ring

private lemma log_ratio_lower_series {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9) <
      Real.log ((1 + x) / (1 - x)) := by
  let f : ℝ → ℝ := fun t =>
    Real.log (1 + t) - Real.log (1 - t) -
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)
  have hdf : ∀ t ∈ Set.Icc 0 x,
      HasDerivAt f (2 * t ^ 10 / (1 - t ^ 2)) t := by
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
        (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9))
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8)) t := by
      have hpoly := ((((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)).add ((hasDerivAt_pow 7 t).div_const 7)).add
        ((hasDerivAt_pow 9 t).div_const 9)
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
        have hnum : 0 < 2 * t ^ 10 := by positivity
        exact div_pos hnum hden)
  have h0x : f 0 < f x := hsm ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  have hf0 : f 0 = 0 := by dsimp [f]; simp
  rw [hf0] at h0x
  dsimp [f] at h0x
  rw [Real.log_div (by linarith) (by linarith)]
  linarith

private lemma log_ratio_upper_series {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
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
    have hd_den : HasDerivAt (fun u : ℝ => 7 * (1 - u ^ 2)) (7 * (-(2 * t ^ 1))) t := by
      exact ((hasDerivAt_pow 2 t).const_sub 1).const_mul 7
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

private lemma prop4_bounds {k : ℕ} (hk : 1 ≤ k) :
    phiLo (k : ℝ) - phiLo ((k + 1 : ℕ) : ℝ) <
      Real.log (stirlingRatio k) - Real.log (stirlingRatio (k + 1)) ∧
    Real.log (stirlingRatio k) - Real.log (stirlingRatio (k + 1)) <
      phiHi (k : ℝ) - phiHi ((k + 1 : ℕ) : ℝ) := by
  rw [log_stirlingRatio_sub hk]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set m : ℝ := (k : ℝ)
  have hm1 : 1 ≤ m := hk_real
  have hm : 0 < m := by linarith
  have hm1_pos : 0 < m + 1 := by linarith
  have h2m1_pos : 0 < 2 * m + 1 := by linarith
  set x : ℝ := 1 / (2 * m + 1)
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := by
    dsimp [x]
    rw [div_lt_one h2m1_pos]
    linarith
  have hrat : (1 + x) / (1 - x) = 1 + 1 / m := by
    dsimp [x]
    have h1mx : 1 - 1 / (2 * m + 1) ≠ 0 := by
      have : 1 - 1 / (2 * m + 1) = 2 * m / (2 * m + 1) := by field_simp [h2m1_pos.ne']; ring
      rw [this]; positivity
    field_simp [h2m1_pos.ne', hm.ne', h1mx]
    ring
  have hlo_ser := log_ratio_lower_series hx0 hx1
  have hhi_ser := log_ratio_upper_series hx0 hx1
  rw [hrat] at hlo_ser hhi_ser
  have hcast : ((k + 1 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; rfl
  rw [hcast]
  constructor
  · have hmul : (m + 1 / 2) * (2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9)) - 1 <
        (m + 1 / 2) * Real.log (1 + 1 / m) - 1 := by
      nlinarith [hlo_ser]
    have halg : ((m + 1 / 2) * (2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9)) - 1) -
        (phiLo m - phiLo (m + 1)) =
        (9660 * m ^ 12 + 57960 * m ^ 11 + 160046 * m ^ 10 + 268930 * m ^ 9 +
          306162 * m ^ 8 + 248628 * m ^ 7 + 147595 * m ^ 6 + 64533 * m ^ 5 +
          20643 * m ^ 4 + 4717 * m ^ 3 + 731 * m ^ 2 + 69 * m + 3) /
        (5040 * m ^ 7 * (m + 1) ^ 7 * (2 * m + 1) ^ 8) := by
      dsimp [phiLo, x]
      field_simp [hm.ne', hm1_pos.ne', h2m1_pos.ne']
      ring
    have hpos : 0 < ((m + 1 / 2) * (2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9)) - 1) -
        (phiLo m - phiLo (m + 1)) := by
      rw [halg]; positivity
    linarith
  · have hmul : (m + 1 / 2) * Real.log (1 + 1 / m) - 1 <
        (m + 1 / 2) * (2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - x ^ 2)))) - 1 := by
      nlinarith [hhi_ser]
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
    have halg : (phiHi m - phiHi (m + 1)) -
        ((m + 1 / 2) * (2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - x ^ 2)))) - 1) =
        (652 * m ^ 8 + 2608 * m ^ 7 + 4372 * m ^ 6 + 3988 * m ^ 5 +
          2136 * m ^ 4 + 668 * m ^ 3 + 112 * m ^ 2 + 8 * m) /
        (10080 * m ^ 6 * (m + 1) ^ 6 * (2 * m + 1) ^ 4) := by
      have h1mx2_eq : 1 - x ^ 2 = 4 * m * (m + 1) / (2 * m + 1) ^ 2 := by
        dsimp [x]; field_simp [h2m1_pos.ne']; ring
      rw [h1mx2_eq]
      dsimp [phiHi, x]
      field_simp [hm.ne', hm1_pos.ne', h2m1_pos.ne']
      ring
    have hpos : 0 < (phiHi m - phiHi (m + 1)) -
        ((m + 1 / 2) * (2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - x ^ 2)))) - 1) := by
      rw [halg]; positivity
    linarith

private lemma log_stirlingRatio_tendsto :
    Filter.Tendsto (fun k : ℕ => Real.log (stirlingRatio k)) Filter.atTop (nhds 0) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hrat : Filter.Tendsto stirlingRatio Filter.atTop (nhds 1) := by
    have hd := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
    rw [div_self hpi] at hd
    exact hd
  simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hrat

private lemma phiLo_tendsto :
    Filter.Tendsto (fun k : ℕ => phiLo (k : ℝ)) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (((hinv.const_mul (1 / 12 : ℝ)).sub ((hinv.pow 3).const_mul (1 / 360 : ℝ))).add
    ((hinv.pow 5).const_mul (1 / 1260 : ℝ))).sub ((hinv.pow 7).const_mul (1 / 1680 : ℝ))
  simp only [mul_zero, zero_pow (by omega : 3 ≠ 0), zero_pow (by omega : 5 ≠ 0),
    zero_pow (by omega : 7 ≠ 0), sub_self, add_zero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  dsimp [phiLo]
  ring

private lemma phiHi_tendsto :
    Filter.Tendsto (fun k : ℕ => phiHi (k : ℝ)) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := ((hinv.const_mul (1 / 12 : ℝ)).sub ((hinv.pow 3).const_mul (1 / 360 : ℝ))).add
    ((hinv.pow 5).const_mul (1 / 1260 : ℝ))
  simp only [mul_zero, zero_pow (by omega : 3 ≠ 0), zero_pow (by omega : 5 ≠ 0),
    sub_self, add_zero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  dsimp [phiHi]
  ring

private lemma prop5_log_bounds {n : ℕ} (hn : 1 ≤ n) :
    phiLo (n : ℝ) < Real.log (stirlingRatio n) ∧
    Real.log (stirlingRatio n) < phiHi (n : ℝ) := by
  constructor
  · let u : ℕ → ℝ := fun M => Real.log (stirlingRatio (n + M)) - phiLo ((n + M : ℕ) : ℝ)
    have hdec : ∀ M : ℕ, u (M + 1) < u M := fun M => by
      have h := (prop4_bounds (k := n + M) (by omega)).1
      dsimp [u]
      rw [show n + (M + 1) = n + M + 1 by omega]
      linarith
    have hanti : StrictAnti u := strictAnti_nat_of_succ_lt hdec
    have htend : Filter.Tendsto u Filter.atTop (nhds 0) := by
      have h1 := log_stirlingRatio_tendsto.comp (Filter.tendsto_add_atTop_nat n)
      have h2 := phiLo_tendsto.comp (Filter.tendsto_add_atTop_nat n)
      have hs := h1.sub h2
      rw [sub_self] at hs
      refine hs.congr (fun M => ?_)
      dsimp [u, Function.comp_apply]
      rw [add_comm]
    have hu1 : 0 ≤ u 1 := le_of_tendsto htend (by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      exact hanti.antitone hM)
    have hu0 : u 1 < u 0 := hdec 0
    have hpos : 0 < u 0 := by linarith
    dsimp [u] at hpos
    simpa using hpos
  · let v : ℕ → ℝ := fun M => phiHi ((n + M : ℕ) : ℝ) - Real.log (stirlingRatio (n + M))
    have hdec : ∀ M : ℕ, v (M + 1) < v M := fun M => by
      have h := (prop4_bounds (k := n + M) (by omega)).2
      dsimp [v]
      rw [show n + (M + 1) = n + M + 1 by omega]
      linarith
    have hanti : StrictAnti v := strictAnti_nat_of_succ_lt hdec
    have htend : Filter.Tendsto v Filter.atTop (nhds 0) := by
      have h1 := phiHi_tendsto.comp (Filter.tendsto_add_atTop_nat n)
      have h2 := log_stirlingRatio_tendsto.comp (Filter.tendsto_add_atTop_nat n)
      have hs := h1.sub h2
      rw [sub_self] at hs
      refine hs.congr (fun M => ?_)
      dsimp [v, Function.comp_apply]
      rw [add_comm]
    have hv1 : 0 ≤ v 1 := le_of_tendsto htend (by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      exact hanti.antitone hM)
    have hv0 : v 1 < v 0 := hdec 0
    have hpos : 0 < v 0 := by linarith
    dsimp [v] at hpos
    simpa using hpos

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

private lemma ch18GammaH_nat_eq {n : ℕ} (hn : 1 ≤ n) :
    ch18GammaH (n : ℝ) =
      8 * (n : ℝ) ^ 3 * stirlingRatio n ^ 6 - (8 * (n : ℝ) ^ 3 + 4 * (n : ℝ) ^ 2 + (n : ℝ)) := by
  dsimp [ch18GammaH, stirlingRatio, Stirling.stirlingSeq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hpi_sqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [Real.rpow_natCast, show (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial]
  congr 1
  have hsqrt6 : Real.sqrt (2 * (n : ℝ)) ^ 6 = 8 * (n : ℝ) ^ 3 := by
    calc Real.sqrt (2 * (n : ℝ)) ^ 6
        = (Real.sqrt (2 * (n : ℝ)) ^ 2) ^ 3 := by ring
      _ = (2 * (n : ℝ)) ^ 3 := by rw [Real.sq_sqrt h2n_pos.le]
      _ = 8 * (n : ℝ) ^ 3 := by ring
  have hrhs :
      8 * (n : ℝ) ^ 3 * ((n.factorial : ℝ) / (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) / Real.sqrt Real.pi) ^ 6 =
        (n.factorial : ℝ) ^ 6 / (((n : ℝ) / Real.exp 1) ^ n) ^ 6 / Real.sqrt Real.pi ^ 6 := by
    rw [div_pow, div_pow, mul_pow, hsqrt6]
    have h8 : 8 * (n : ℝ) ^ 3 ≠ 0 := by positivity
    have hpow_ne : (((n : ℝ) / Real.exp 1) ^ n) ^ 6 ≠ 0 := by positivity
    field_simp [hpi_sqrt, h8, hpow_ne]
  rw [hrhs, div_pow, mul_pow, div_pow, div_pow]
  field_simp [hpi_sqrt, hn_pos.ne', he_pos.ne']
  rw [← mul_pow, ← mul_pow, mul_div_cancel₀ _ he_pos.ne']

private lemma case_n_eq_1 :
    1 - 11 / (8 * ((1 : ℕ) : ℝ)) + 79 / (112 * ((1 : ℕ) : ℝ) ^ 2) <
      30 * ch18GammaH ((1 : ℕ) : ℝ) ∧
    30 * ch18GammaH ((1 : ℕ) : ℝ) <
      1 - 11 / (8 * ((1 : ℕ) : ℝ)) + 79 / (112 * ((1 : ℕ) : ℝ) ^ 2) +
        20 / (33 * ((1 : ℕ) : ℝ) ^ 3) := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hval : ch18GammaH ((1 : ℕ) : ℝ) = Real.exp 1 ^ 6 / Real.pi ^ 3 - 13 := by
    rw [ch18GammaH_nat_eq (by omega : 1 ≤ 1)]
    dsimp [stirlingRatio, Stirling.stirlingSeq]
    push_cast
    have hsq : Real.sqrt Real.pi ^ 6 = Real.pi ^ 3 := by
      calc Real.sqrt Real.pi ^ 6 = (Real.sqrt Real.pi ^ 2) ^ 3 := by ring
        _ = Real.pi ^ 3 := by rw [Real.sq_sqrt hpi_pos.le]
    have hsq2 : Real.sqrt (2 * 1 : ℝ) ^ 6 = (8 : ℝ) := by
      rw [show (2 * 1 : ℝ) = 2 by norm_num,
        show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [div_pow, div_pow, mul_pow, hsq, hsq2]
    field_simp [hpi_pos.ne', (Real.exp_pos 1).ne']
    ring
  rw [hval]
  have hpi3_pos : (0 : ℝ) < Real.pi ^ 3 := by positivity
  have h_lhs_num : 1 - 11 / (8 * ((1 : ℕ) : ℝ)) + 79 / (112 * ((1 : ℕ) : ℝ) ^ 2) = 37 / 112 := by
    norm_num
  have h_rhs_num : 1 - 11 / (8 * ((1 : ℕ) : ℝ)) + 79 / (112 * ((1 : ℕ) : ℝ) ^ 2) +
      20 / (33 * ((1 : ℕ) : ℝ) ^ 3) = 3461 / 3696 := by
    norm_num
  rw [h_rhs_num, h_lhs_num]
  have h30 : 30 * (Real.exp 1 ^ 6 / Real.pi ^ 3 - 13) = 30 * Real.exp 1 ^ 6 / Real.pi ^ 3 - 390 := by
    ring
  rw [h30]
  constructor
  · have hlt : (37 / 112 + 390 : ℝ) * Real.pi ^ 3 < 30 * Real.exp 1 ^ 6 := by
      calc (37 / 112 + 390 : ℝ) * Real.pi ^ 3
          < (37 / 112 + 390 : ℝ) * (3.141593 : ℝ) ^ 3 := by gcongr
        _ < 30 * (2.7182818283 : ℝ) ^ 6 := by norm_num
        _ < 30 * Real.exp 1 ^ 6 := by gcongr
    have hdiv : (37 / 112 + 390 : ℝ) < 30 * Real.exp 1 ^ 6 / Real.pi ^ 3 :=
      (lt_div_iff₀ hpi3_pos).mpr hlt
    linarith
  · have hlt : 30 * Real.exp 1 ^ 6 < (3461 / 3696 + 390 : ℝ) * Real.pi ^ 3 := by
      calc 30 * Real.exp 1 ^ 6
          < 30 * (2.7182818286 : ℝ) ^ 6 := by gcongr
        _ < (3461 / 3696 + 390 : ℝ) * (3.141592 : ℝ) ^ 3 := by norm_num
        _ < (3461 / 3696 + 390 : ℝ) * Real.pi ^ 3 := by gcongr
    have hdiv : 30 * Real.exp 1 ^ 6 / Real.pi ^ 3 < (3461 / 3696 + 390 : ℝ) :=
      (div_lt_iff₀ hpi3_pos).mpr hlt
    linarith

private lemma case_n_eq_2 :
    1 - 11 / (8 * ((2 : ℕ) : ℝ)) + 79 / (112 * ((2 : ℕ) : ℝ) ^ 2) <
      30 * ch18GammaH ((2 : ℕ) : ℝ) ∧
    30 * ch18GammaH ((2 : ℕ) : ℝ) <
      1 - 11 / (8 * ((2 : ℕ) : ℝ)) + 79 / (112 * ((2 : ℕ) : ℝ) ^ 2) +
        20 / (33 * ((2 : ℕ) : ℝ) ^ 3) := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hval : ch18GammaH ((2 : ℕ) : ℝ) = Real.exp 1 ^ 12 / (64 * Real.pi ^ 3) - 82 := by
    rw [ch18GammaH_nat_eq (by omega : 1 ≤ 2)]
    dsimp [stirlingRatio, Stirling.stirlingSeq]
    have hsq : Real.sqrt Real.pi ^ 6 = Real.pi ^ 3 := by
      calc Real.sqrt Real.pi ^ 6 = (Real.sqrt Real.pi ^ 2) ^ 3 := by ring
        _ = Real.pi ^ 3 := by rw [Real.sq_sqrt hpi_pos.le]
    have hsq4 : Real.sqrt (2 * 2 : ℝ) ^ 6 = (64 : ℝ) := by norm_num
    rw [div_pow, div_pow, mul_pow, hsq, hsq4]
    field_simp [hpi_pos.ne', (Real.exp_pos 1).ne']
    ring
  rw [hval]
  have hden_pos : (0 : ℝ) < 64 * Real.pi ^ 3 := by positivity
  have h_lhs_num : 1 - 11 / (8 * ((2 : ℕ) : ℝ)) + 79 / (112 * ((2 : ℕ) : ℝ) ^ 2) = 219 / 448 := by
    norm_num
  have h_rhs_num : 1 - 11 / (8 * ((2 : ℕ) : ℝ)) + 79 / (112 * ((2 : ℕ) : ℝ) ^ 2) +
      20 / (33 * ((2 : ℕ) : ℝ) ^ 3) = 8347 / 14784 := by
    norm_num
  rw [h_rhs_num, h_lhs_num]
  have h30 : 30 * (Real.exp 1 ^ 12 / (64 * Real.pi ^ 3) - 82) =
      30 * Real.exp 1 ^ 12 / (64 * Real.pi ^ 3) - 2460 := by
    ring
  rw [h30]
  constructor
  · have hlt : (219 / 448 + 2460 : ℝ) * (64 * Real.pi ^ 3) < 30 * Real.exp 1 ^ 12 := by
      calc (219 / 448 + 2460 : ℝ) * (64 * Real.pi ^ 3)
          < (219 / 448 + 2460 : ℝ) * (64 * (3.141593 : ℝ) ^ 3) := by gcongr
        _ < 30 * (2.7182818283 : ℝ) ^ 12 := by norm_num
        _ < 30 * Real.exp 1 ^ 12 := by gcongr
    have hdiv : (219 / 448 + 2460 : ℝ) < 30 * Real.exp 1 ^ 12 / (64 * Real.pi ^ 3) :=
      (lt_div_iff₀ hden_pos).mpr hlt
    linarith
  · have hlt : 30 * Real.exp 1 ^ 12 < (8347 / 14784 + 2460 : ℝ) * (64 * Real.pi ^ 3) := by
      calc 30 * Real.exp 1 ^ 12
          < 30 * (2.7182818286 : ℝ) ^ 12 := by gcongr
        _ < (8347 / 14784 + 2460 : ℝ) * (64 * (3.141592 : ℝ) ^ 3) := by norm_num
        _ < (8347 / 14784 + 2460 : ℝ) * (64 * Real.pi ^ 3) := by gcongr
    have hdiv : 30 * Real.exp 1 ^ 12 / (64 * Real.pi ^ 3) < (8347 / 14784 + 2460 : ℝ) :=
      (div_lt_iff₀ hden_pos).mpr hlt
    linarith

private lemma case_n_ge_3 {n : ℕ} (hn3 : 3 ≤ n) :
    1 - 11 / (8 * (n : ℝ)) + 79 / (112 * (n : ℝ) ^ 2) < 30 * ch18GammaH (n : ℝ) ∧
    30 * ch18GammaH (n : ℝ) <
      1 - 11 / (8 * (n : ℝ)) + 79 / (112 * (n : ℝ) ^ 2) + 20 / (33 * (n : ℝ) ^ 3) := by
  have hn1 : 1 ≤ n := by omega
  have hlog := prop5_log_bounds hn1
  have hsr_pos : 0 < stirlingRatio n := stirlingRatio_pos hn1
  have hsr6_eq : stirlingRatio n ^ 6 = Real.exp (6 * Real.log (stirlingRatio n)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hsr_pos]
    norm_num
  have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  set x : ℝ := (n : ℝ)
  have hx3 : 3 ≤ x := hn3_real
  have hx : 0 < x := by linarith
  set m : ℝ := x - 3
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have hxm : x = m + 3 := by dsimp [m]; ring
  rw [ch18GammaH_nat_eq hn1]
  change 1 - 11 / (8 * x) + 79 / (112 * x ^ 2) <
      30 * (8 * x ^ 3 * stirlingRatio n ^ 6 - (8 * x ^ 3 + 4 * x ^ 2 + x)) ∧
    30 * (8 * x ^ 3 * stirlingRatio n ^ 6 - (8 * x ^ 3 + 4 * x ^ 2 + x)) <
      1 - 11 / (8 * x) + 79 / (112 * x ^ 2) + 20 / (33 * x ^ 3)
  constructor
  · set q : ℝ := 1 / (2 * x) - 1 / (60 * x ^ 3) + 1 / (210 * x ^ 5) - 1 / (280 * x ^ 7)
    set q0 : ℝ := 1 / (2 * x) - 1 / (60 * x ^ 3)
    have hq_eq : 6 * phiLo x = q := by dsimp [phiLo, q]; ring
    have hexp_lt : Real.exp q < stirlingRatio n ^ 6 := by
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
    have hTlo_lt : Tlo < stirlingRatio n ^ 6 := by
      have hp : 0 < (1 + q + q ^ 2 / 2 + q0 ^ 3 / 6 + q0 ^ 4 / 24 + q0 ^ 5 / 120) - Tlo := by
        rw [hpoly]; positivity
      linarith
    have hm240 : 240 * x ^ 3 * Tlo < 240 * x ^ 3 * stirlingRatio n ^ 6 :=
      mul_lt_mul_of_pos_left hTlo_lt (by positivity)
    have h240_eq : 240 * x ^ 3 * Tlo =
        240 * x ^ 3 + 120 * x ^ 2 + 30 * x + 1 - 11 / (8 * x) + 79 / (112 * x ^ 2) := by
      dsimp [Tlo]; field_simp [hx.ne']; ring
    linarith
  · set r : ℝ := 1 / (2 * x) - 1 / (60 * x ^ 3) + 1 / (210 * x ^ 5)
    set rub : ℝ := 1 / (2 * x) - 13 / (840 * x ^ 3)
    have hr_eq : 6 * phiHi x = r := by dsimp [phiHi, r]; ring
    have hlt_exp : stirlingRatio n ^ 6 < Real.exp r := by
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
    have hsr_lt_Thi : stirlingRatio n ^ 6 < Thi := by
      have hp : 0 < Thi - (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + rub ^ 4 / 24 +
          (1 / (2 * x)) ^ 5 / 120 + (6 / 5 : ℝ) * (1 / (2 * x)) ^ 6 / 720) := by
        rw [hpoly]; positivity
      linarith
    have hm240 : 240 * x ^ 3 * stirlingRatio n ^ 6 < 240 * x ^ 3 * Thi :=
      mul_lt_mul_of_pos_left hsr_lt_Thi (by positivity)
    have h240_eq : 240 * x ^ 3 * Thi =
        240 * x ^ 3 + 120 * x ^ 2 + 30 * x + 1 - 11 / (8 * x) + 79 / (112 * x ^ 2) +
          20 / (33 * x ^ 3) := by
      dsimp [Thi]; field_simp [hx.ne']; ring
    linarith

end HirschhornVillarinoHelpers

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    1 - 11 / (8 * (n : ℝ)) + 79 / (112 * (n : ℝ) ^ 2) < 30 * ch18GammaH (n : ℝ) ∧
      30 * ch18GammaH (n : ℝ)
        < 1 - 11 / (8 * (n : ℝ)) + 79 / (112 * (n : ℝ) ^ 2) + 20 / (33 * (n : ℝ) ^ 3) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact case_n_eq_1
  · have hn2' : 2 ≤ n := hn2
    rcases eq_or_lt_of_le hn2' with rfl | hn3
    · exact case_n_eq_2
    · exact case_n_ge_3 hn3
