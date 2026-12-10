-- Prove2me | solution 1 for RamanujanLostNotebook.PartIV.entry_6_2_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-10T13:49:03.080732+00:00
-- url     : https://prove2.me/submissions/cba0a96d-cce4-4fae-9646-fc35ff6959e5

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.GammaDeriv

set_option autoImplicit false

open MeasureTheory

section Entry622Helpers

private lemma ae_uIoc_mem_Ioo :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (0 : ℝ) 1 → x ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [h1] with x hx1 hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩

private lemma ae_restrict_uIoc_mem_Ioo :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.uIoc (0 : ℝ) 1)),
      x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_uIoc]
  exact ae_uIoc_mem_Ioo

private lemma ae_restrict_Icc_mem_Ioo :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)),
      x ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (0 : ℝ) := by
    rw [ae_iff]; simp
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (1 : ℝ) := by
    rw [ae_iff]; simp
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h0, h1] with x hx0 hx1 hmem
  exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hx0), lt_of_le_of_ne hmem.2 hx1⟩

private lemma aestronglyMeasurable_uIoc_of_continuousOn_Ioo {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo 0 1)) :
    AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Set.uIoc (0 : ℝ) 1)) := by
  rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact hf.aestronglyMeasurable measurableSet_Ioo

private noncomputable def slopeBound (β : ℝ) : ℝ :=
  |β| * Real.exp (|β - 1| * Real.log 2)

private lemma rpow_le_exp_log_two_of_mem_Icc {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) (γ : ℝ) :
    x ^ γ ≤ Real.exp (|γ| * Real.log 2) := by
  have hx_pos : 0 < x := by linarith
  rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  apply Real.exp_le_exp.mpr
  have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx1
  have hlog_ge : -Real.log 2 ≤ Real.log x := by
    have h12 : Real.log ((2 : ℝ)⁻¹) ≤ Real.log x :=
      Real.log_le_log (by positivity) (by norm_num at hx0 ⊢; exact hx0)
    rwa [Real.log_inv] at h12
  have habs_log : |Real.log x| ≤ Real.log 2 := by
    rw [abs_of_nonpos hlog_nonpos]
    linarith
  calc γ * Real.log x ≤ |γ * Real.log x| := le_abs_self _
    _ = |γ| * |Real.log x| := abs_mul γ (Real.log x)
    _ ≤ |γ| * Real.log 2 := mul_le_mul_of_nonneg_left habs_log (abs_nonneg γ)

private lemma abs_one_sub_rpow_div_le {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x < 1) (β : ℝ) :
    |(1 - x ^ β) / (1 - x)| ≤ slopeBound β := by
  have hcont : ContinuousOn (fun u : ℝ => u ^ β) (Set.Icc x 1) := by
    refine ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl ?_)
    have : 0 < u := lt_of_lt_of_le (by norm_num) (le_trans hx0 hu.1)
    exact this.ne'
  have hderiv : ∀ u ∈ Set.Ioo x 1,
      HasDerivAt (fun t : ℝ => t ^ β) (β * u ^ (β - 1)) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) (le_trans hx0 hu.1.le)
    simpa using Real.hasDerivAt_rpow_const (x := u) (p := β) (Or.inl hu_pos.ne')
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ β)
    (fun u : ℝ => β * u ^ (β - 1)) hx1 hcont hderiv
  rw [Real.one_rpow] at hEq
  rw [← hEq, abs_mul]
  have hξ_pos : 0 < ξ := lt_of_lt_of_le (by norm_num) (le_trans hx0 hξ.1.le)
  rw [abs_of_pos (Real.rpow_pos_of_pos hξ_pos (β - 1))]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_exp_log_two_of_mem_Icc (le_trans hx0 hξ.1.le) hξ.2.le (β - 1)) (abs_nonneg β)

private lemma one_sub_rpow_bounds {b x : ℝ} (hb : 1 < b) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    b * x ^ (b - 1) * (1 - x) ≤ 1 - x ^ b ∧ 1 - x ^ b ≤ b * (1 - x) := by
  have hcont : ContinuousOn (fun u : ℝ => u ^ b) (Set.Icc x 1) :=
    ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr (by linarith))
  have hderiv : ∀ u ∈ Set.Ioo x 1,
      HasDerivAt (fun t : ℝ => t ^ b) (b * u ^ (b - 1)) u := by
    intro u hu
    have hu_pos : 0 < u := lt_trans hx.1 hu.1
    simpa using Real.hasDerivAt_rpow_const (x := u) (p := b) (Or.inl hu_pos.ne')
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ b)
    (fun u : ℝ => b * u ^ (b - 1)) hx.2 hcont hderiv
  rw [Real.one_rpow] at hEq
  have hsub_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hmul : 1 - x ^ b = b * ξ ^ (b - 1) * (1 - x) :=
    ((eq_div_iff hsub_pos.ne').mp hEq).symm
  have hlo : x ^ (b - 1) ≤ ξ ^ (b - 1) :=
    Real.rpow_le_rpow hx.1.le hξ.1.le (by linarith)
  have hhi : ξ ^ (b - 1) ≤ 1 := by
    calc ξ ^ (b - 1) ≤ (1 : ℝ) ^ (b - 1) :=
          Real.rpow_le_rpow (lt_trans hx.1 hξ.1).le hξ.2.le (by linarith)
      _ = 1 := Real.one_rpow (b - 1)
  have hb_nn : 0 ≤ b := by linarith
  rw [hmul]
  constructor
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hb_nn) hsub_pos.le
  · simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hb_nn) hsub_pos.le

private noncomputable def h0 (b x : ℝ) : ℝ :=
  1 / (1 - x) - b * x ^ (b - 1) / (1 - x ^ b)

private noncomputable def h0Bound (b : ℝ) : ℝ :=
  2 + (2 : ℝ) ^ (b - 1) * slopeBound (b - 1)

private lemma h0_nonneg_and_le {b x : ℝ} (hb : 1 < b) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ h0 b x ∧ h0 b x ≤ h0Bound b := by
  have ⟨hlo, hhi⟩ := one_sub_rpow_bounds hb hx
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hxb_pos : 0 < x ^ (b - 1) := Real.rpow_pos_of_pos hx.1 (b - 1)
  have h1xb_pos : 0 < 1 - x ^ b := lt_of_lt_of_le (by positivity) hlo
  have h0_eq : h0 b x = (1 - x ^ b - b * x ^ (b - 1) * (1 - x)) / ((1 - x) * (1 - x ^ b)) := by
    dsimp [h0]
    field_simp [h1x_pos.ne', h1xb_pos.ne']
  have hnonneg : 0 ≤ h0 b x := by
    rw [h0_eq]
    exact div_nonneg (by linarith) (by positivity)
  refine ⟨hnonneg, ?_⟩
  have h_extra_nonneg : 0 ≤ (2 : ℝ) ^ (b - 1) * slopeBound (b - 1) := by
    dsimp [slopeBound]
    positivity
  by_cases hx_half : x ≤ 1 / 2
  · have h_sub_nonneg : 0 ≤ b * x ^ (b - 1) / (1 - x ^ b) := by positivity
    have h_le2 : h0 b x ≤ 2 := by
      have h1 : h0 b x ≤ 1 / (1 - x) := by
        dsimp [h0]; linarith
      have h2 : 1 / (1 - x) ≤ 2 := by
        rw [div_le_iff₀ h1x_pos]
        linarith
      exact le_trans h1 h2
    dsimp [h0Bound]
    linarith
  · rw [not_le] at hx_half
    have hnum_le : 1 - x ^ b - b * x ^ (b - 1) * (1 - x) ≤
        b * (1 - x) * (1 - x ^ (b - 1)) := by
      linarith
    have hden_ge : (1 - x) * (b * x ^ (b - 1) * (1 - x)) ≤ (1 - x) * (1 - x ^ b) :=
      mul_le_mul_of_nonneg_left hlo h1x_pos.le
    have hden_lb_pos : 0 < (1 - x) * (b * x ^ (b - 1) * (1 - x)) := by positivity
    have hquot : h0 b x ≤ (1 - x ^ (b - 1)) / (x ^ (b - 1) * (1 - x)) := by
      rw [h0_eq]
      calc (1 - x ^ b - b * x ^ (b - 1) * (1 - x)) / ((1 - x) * (1 - x ^ b))
          ≤ (b * (1 - x) * (1 - x ^ (b - 1))) /
              ((1 - x) * (b * x ^ (b - 1) * (1 - x))) :=
            div_le_div₀ (by
              have : x ^ (b - 1) ≤ 1 := by
                calc x ^ (b - 1) ≤ (1 : ℝ) ^ (b - 1) :=
                      Real.rpow_le_rpow hx.1.le hx.2.le (by linarith)
                  _ = 1 := Real.one_rpow _
              have hb0 : 0 ≤ b * (1 - x) := by positivity
              exact mul_nonneg hb0 (by linarith))
              hnum_le hden_lb_pos hden_ge
        _ = (1 - x ^ (b - 1)) / (x ^ (b - 1) * (1 - x)) := by
            field_simp [h1x_pos.ne', hxb_pos.ne', (show b ≠ 0 by linarith)]
    have hx_pow_ge : ((2 : ℝ) ^ (b - 1))⁻¹ ≤ x ^ (b - 1) := by
      have hhalf : ((2 : ℝ)⁻¹) ^ (b - 1) ≤ x ^ (b - 1) :=
        Real.rpow_le_rpow (by positivity) (by norm_num at hx_half ⊢; exact hx_half.le) (by linarith)
      rwa [Real.inv_rpow (by norm_num)] at hhalf
    have hinv_le : (x ^ (b - 1))⁻¹ ≤ (2 : ℝ) ^ (b - 1) := by
      have hp : 0 < ((2 : ℝ) ^ (b - 1))⁻¹ := by positivity
      simpa using inv_anti₀ hp hx_pow_ge
    have hsl := le_trans (le_abs_self _) (abs_one_sub_rpow_div_le hx_half.le hx.2 (b - 1))
    have hsl_nonneg : 0 ≤ (1 - x ^ (b - 1)) / (1 - x) := by
      have : x ^ (b - 1) ≤ 1 := by
        calc x ^ (b - 1) ≤ (1 : ℝ) ^ (b - 1) :=
              Real.rpow_le_rpow hx.1.le hx.2.le (by linarith)
          _ = 1 := Real.one_rpow _
      exact div_nonneg (by linarith) h1x_pos.le
    have hprod : (1 - x ^ (b - 1)) / (x ^ (b - 1) * (1 - x)) ≤
        (2 : ℝ) ^ (b - 1) * slopeBound (b - 1) := by
      rw [show (1 - x ^ (b - 1)) / (x ^ (b - 1) * (1 - x)) =
          (x ^ (b - 1))⁻¹ * ((1 - x ^ (b - 1)) / (1 - x)) by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring]
      exact mul_le_mul hinv_le hsl hsl_nonneg (by positivity)
    dsimp [h0Bound]
    linarith

private lemma continuousOn_h0 {b : ℝ} (hb : 1 < b) :
    ContinuousOn (h0 b) (Set.Ioo 0 1) := by
  intro x hx
  have ⟨hlo, _⟩ := one_sub_rpow_bounds hb hx
  have h1x_ne : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have h1xb_ne : 1 - x ^ b ≠ 0 := (lt_of_lt_of_le (by
    have : 0 < x ^ (b - 1) := Real.rpow_pos_of_pos hx.1 (b - 1)
    have : 0 < 1 - x := sub_pos.mpr hx.2
    positivity) hlo).ne'
  have hc1 : ContinuousAt (fun u : ℝ => 1 / (1 - u)) x :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1x_ne
  have hc2 : ContinuousAt (fun u : ℝ => b * u ^ (b - 1)) x :=
    continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl hx.1.ne'))
  have hc3 : ContinuousAt (fun u : ℝ => 1 - u ^ b) x :=
    continuousAt_const.sub (ContinuousAt.rpow_const continuousAt_id (Or.inl hx.1.ne'))
  exact (hc1.sub (hc2.div hc3 h1xb_ne)).continuousWithinAt

private lemma intervalIntegrable_h0 {b : ℝ} (hb : 1 < b) :
    IntervalIntegrable (h0 b) volume 0 1 := by
  refine (intervalIntegrable_const (c := h0Bound b)).mono_fun'
    (aestronglyMeasurable_uIoc_of_continuousOn_Ioo (continuousOn_h0 hb)) ?_
  filter_upwards [ae_restrict_uIoc_mem_Ioo] with x hx
  have ⟨h0_nn, h0_ub⟩ := h0_nonneg_and_le hb hx
  rwa [Real.norm_of_nonneg h0_nn]

private lemma integral_h0 {b : ℝ} (hb : 1 < b) :
    (∫ x in (0 : ℝ)..1, h0 b x) = Real.log b := by
  have hb_pos : 0 < b := by linarith
  have h0_int := intervalIntegrable_h0 hb
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_lt : ∀ n : ℕ, ε n < 1 / 2 := by
    intro n
    dsimp [ε]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 3)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 3 tendsto_natCast_atTop_atTop
    exact ht.inv_tendsto_atTop.congr (fun _ => inv_eq_one_div _)
  have hFTC : ∀ n : ℕ,
      (∫ x in ε n..(1 - ε n), h0 b x) =
        Real.log ((1 - (1 - ε n) ^ b) / ε n) -
          Real.log ((1 - (ε n) ^ b) / (1 - ε n)) := by
    intro n
    have hle : ε n ≤ 1 - ε n := by linarith [hε_lt n]
    let L : ℝ → ℝ := fun x => Real.log (1 - x ^ b) - Real.log (1 - x)
    have hd : ∀ x ∈ Set.uIcc (ε n) (1 - ε n), HasDerivAt L (h0 b x) x := by
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (hε_pos n) hx.1, lt_of_le_of_lt hx.2 (by linarith [hε_pos n])⟩
      have ⟨hlo, _⟩ := one_sub_rpow_bounds hb hx_mem
      have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_mem.2
      have hxb_pos : 0 < x ^ (b - 1) := Real.rpow_pos_of_pos hx_mem.1 (b - 1)
      have h1xb_pos : 0 < 1 - x ^ b := lt_of_lt_of_le (by positivity) hlo
      have hd1 : HasDerivAt (fun u : ℝ => 1 - u ^ b) (-(b * x ^ (b - 1))) x := by
        simpa using (Real.hasDerivAt_rpow_const (x := x) (p := b)
          (Or.inl hx_mem.1.ne')).const_sub 1
      have hd2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub 1
      have hdL := (hd1.log h1xb_pos.ne').sub (hd2.log h1x_pos.ne')
      refine hdL.congr_deriv ?_
      dsimp [h0]
      ring
    have hint_sub : IntervalIntegrable (h0 b) volume (ε n) (1 - ε n) :=
      h0_int.mono_set (by
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
        intro x hx
        exact ⟨le_trans (hε_pos n).le hx.1, le_trans hx.2 (by linarith [hε_pos n])⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_sub]
    dsimp [L]
    have h_hi_in : 1 - ε n ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hε_lt n], by linarith [hε_pos n]⟩
    have h_lo_in : ε n ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hε_pos n, by linarith [hε_lt n]⟩
    have h_hi_1xb : 0 < 1 - (1 - ε n) ^ b := by
      have ⟨hlo, _⟩ := one_sub_rpow_bounds hb h_hi_in
      have hp1 : 0 < (1 - ε n) ^ (b - 1) := Real.rpow_pos_of_pos h_hi_in.1 (b - 1)
      have hp2 : 0 < 1 - (1 - ε n) := sub_pos.mpr h_hi_in.2
      exact lt_of_lt_of_le (mul_pos (mul_pos hb_pos hp1) hp2) hlo
    have h_lo_1xb : 0 < 1 - (ε n) ^ b := by
      have ⟨hlo, _⟩ := one_sub_rpow_bounds hb h_lo_in
      have hp1 : 0 < (ε n) ^ (b - 1) := Real.rpow_pos_of_pos h_lo_in.1 (b - 1)
      have hp2 : 0 < 1 - ε n := sub_pos.mpr h_lo_in.2
      exact lt_of_lt_of_le (mul_pos (mul_pos hb_pos hp1) hp2) hlo
    have h1sub : 1 - (1 - ε n) = ε n := by ring
    rw [h1sub, ← Real.log_div h_hi_1xb.ne' (hε_pos n).ne',
      ← Real.log_div h_lo_1xb.ne' (sub_pos.mpr h_lo_in.2).ne']
  -- Convergence of LHS to ∫ x in 0..1, h0 b x via continuity of primitive
  let P : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, h0 b x
  have hP_cont : ContinuousOn P (Set.Icc 0 1) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' h0_int
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
    rwa [Set.uIcc_of_le zero_le_one] at hc
  have h_int_eq_P : ∀ n : ℕ,
      (∫ x in ε n..(1 - ε n), h0 b x) = P (1 - ε n) - P (ε n) := by
    intro n
    have h1 : IntervalIntegrable (h0 b) volume 0 (ε n) :=
      h0_int.mono_set (by
        rw [Set.uIcc_of_le (hε_pos n).le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl (by linarith [hε_lt n]))
    have h2 : IntervalIntegrable (h0 b) volume (ε n) (1 - ε n) :=
      h0_int.mono_set (by
        rw [Set.uIcc_of_le (by linarith [hε_lt n]), Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc (hε_pos n).le (by linarith [hε_pos n]))
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    dsimp [P]
    linarith
  have hP_lo : Filter.Tendsto (fun n => P (ε n)) Filter.atTop (nhds (P 0)) := by
    refine (hP_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tendsto ?_)
    exact Filter.Eventually.of_forall (fun n => ⟨(hε_pos n).le, by linarith [hε_lt n]⟩)
  have hP_hi : Filter.Tendsto (fun n => P (1 - ε n)) Filter.atTop (nhds (P 1)) := by
    have h1_sub : Filter.Tendsto (fun n => 1 - ε n) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hε_tendsto
    refine (hP_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1_sub ?_)
    exact Filter.Eventually.of_forall (fun n => ⟨by linarith [hε_lt n], by linarith [hε_pos n]⟩)
  have hLHS_tendsto : Filter.Tendsto (fun n => ∫ x in ε n..(1 - ε n), h0 b x)
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1, h0 b x)) := by
    have hsub := hP_hi.sub hP_lo
    have hP0 : P 0 = 0 := by dsimp [P]; simp
    rw [hP0, sub_zero] at hsub
    exact hsub.congr (fun n => (h_int_eq_P n).symm)
  -- Convergence of RHS to log b
  have h_rpow0 : Filter.Tendsto (fun n => (ε n) ^ b) Filter.atTop (nhds 0) := by
    have hc : ContinuousAt (fun u : ℝ => u ^ b) 0 :=
      ContinuousAt.rpow_const continuousAt_id (Or.inr hb_pos.le)
    have h := hc.tendsto.comp hε_tendsto
    rwa [Real.zero_rpow hb_pos.ne'] at h
  have h_term2 : Filter.Tendsto (fun n => Real.log ((1 - (ε n) ^ b) / (1 - ε n)))
      Filter.atTop (nhds 0) := by
    have hq : Filter.Tendsto (fun n => (1 - (ε n) ^ b) / (1 - ε n))
        Filter.atTop (nhds 1) := by
      have hd := Filter.Tendsto.div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h_rpow0)
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hε_tendsto) (by norm_num)
      norm_num at hd
      exact hd
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    rwa [Real.log_one] at hlog
  have h_term1 : Filter.Tendsto (fun n => Real.log ((1 - (1 - ε n) ^ b) / ε n))
      Filter.atTop (nhds (Real.log b)) := by
    have hd1 : HasDerivAt (fun u : ℝ => u ^ b) b 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := b) (Or.inl one_ne_zero)
    have hsl := hd1.tendsto_slope
    have h1_sub : Filter.Tendsto (fun n => 1 - ε n) Filter.atTop (nhdsWithin 1 {1}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using tendsto_const_nhds.sub hε_tendsto
      · exact Filter.Eventually.of_forall (fun n => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [hε_pos n])
    have hcomp := hsl.comp h1_sub
    have hq : Filter.Tendsto (fun n => (1 - (1 - ε n) ^ b) / ε n) Filter.atTop (nhds b) := by
      refine hcomp.congr (fun n => ?_)
      dsimp [Function.comp]
      rw [slope_def_field, Real.one_rpow]
      have hne : ε n ≠ 0 := (hε_pos n).ne'
      field_simp [hne]
      ring
    exact (Real.continuousAt_log hb_pos.ne').tendsto.comp hq
  have hRHS_tendsto : Filter.Tendsto (fun n => ∫ x in ε n..(1 - ε n), h0 b x)
      Filter.atTop (nhds (Real.log b)) := by
    have hsub := h_term1.sub h_term2
    rw [sub_zero] at hsub
    exact hsub.congr (fun n => (hFTC n).symm)
  exact tendsto_nhds_unique hLHS_tendsto hRHS_tendsto

private noncomputable def gFun (α x : ℝ) : ℝ :=
  (1 - x ^ (α - 1)) / (1 - x)

private noncomputable def gaussI (α : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, gFun α x

private lemma abs_gFun_le {α x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |gFun α x| ≤ (2 + slopeBound (α - 1)) + 2 * x ^ (α - 1) := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hrpow_pos : 0 < x ^ (α - 1) := Real.rpow_pos_of_pos hx.1 (α - 1)
  have hsb_nn : 0 ≤ slopeBound (α - 1) := by dsimp [slopeBound]; positivity
  by_cases hhalf : x < 1 / 2
  · dsimp [gFun]
    rw [abs_div, abs_of_pos h1x_pos]
    have hnum : |1 - x ^ (α - 1)| ≤ 1 + x ^ (α - 1) := by
      have ht := abs_sub (1 : ℝ) (x ^ (α - 1))
      simpa [abs_of_pos hrpow_pos] using ht
    have hdiv : |1 - x ^ (α - 1)| / (1 - x) ≤ 2 * (1 + x ^ (α - 1)) := by
      rw [div_le_iff₀ h1x_pos]
      nlinarith
    linarith
  · rw [not_lt] at hhalf
    have hsl := abs_one_sub_rpow_div_le hhalf hx.2 (α - 1)
    dsimp [gFun]
    linarith

private lemma continuousOn_gFun (α : ℝ) : ContinuousOn (gFun α) (Set.Ioo 0 1) := by
  intro x hx
  have h1x_ne : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hc1 : ContinuousAt (fun u : ℝ => 1 - u ^ (α - 1)) x :=
    continuousAt_const.sub (ContinuousAt.rpow_const continuousAt_id (Or.inl hx.1.ne'))
  have hc2 : ContinuousAt (fun u : ℝ => 1 - u) x :=
    continuousAt_const.sub continuousAt_id
  exact (hc1.div hc2 h1x_ne).continuousWithinAt

private lemma intervalIntegrable_gFun {α : ℝ} (hα : 0 < α) :
    IntervalIntegrable (gFun α) volume 0 1 := by
  have hdom : IntervalIntegrable
      (fun x : ℝ => (2 + slopeBound (α - 1)) + 2 * x ^ (α - 1)) volume 0 1 :=
    intervalIntegrable_const.add
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2)
  refine hdom.mono_fun' (aestronglyMeasurable_uIoc_of_continuousOn_Ioo (continuousOn_gFun α)) ?_
  filter_upwards [ae_restrict_uIoc_mem_Ioo] with x hx
  rw [Real.norm_eq_abs]
  exact abs_gFun_le hx

private lemma intervalIntegrable_gFun_comp_rpow {α b : ℝ} (hα : 0 < α) (hb : 1 < b) :
    IntervalIntegrable (fun x : ℝ => gFun α (x ^ b) * (b * x ^ (b - 1))) volume 0 1 := by
  have hb_pos : 0 < b := by linarith
  have hbα_pos : -1 < b * α - 1 := by nlinarith
  have hdom : IntervalIntegrable
      (fun x : ℝ => b * (2 + slopeBound (α - 1)) + 2 * b * x ^ (b * α - 1)) volume 0 1 :=
    intervalIntegrable_const.add
      ((intervalIntegral.intervalIntegrable_rpow' hbα_pos).const_mul (2 * b))
  have hcont : ContinuousOn (fun x : ℝ => gFun α (x ^ b) * (b * x ^ (b - 1))) (Set.Ioo 0 1) := by
    intro x hx
    have hxb_in : x ^ b ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos hx.1 b, Real.rpow_lt_one hx.1.le hx.2 hb_pos⟩
    have hc_pow : ContinuousAt (fun u : ℝ => u ^ b) x :=
      ContinuousAt.rpow_const continuousAt_id (Or.inl hx.1.ne')
    have hc_g : ContinuousAt (gFun α) (x ^ b) :=
      (continuousOn_gFun α (x ^ b) hxb_in).continuousAt (Ioo_mem_nhds hxb_in.1 hxb_in.2)
    have hc_d : ContinuousAt (fun u : ℝ => b * u ^ (b - 1)) x :=
      continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl hx.1.ne'))
    exact ((ContinuousAt.comp (g := gFun α) (f := fun u : ℝ => u ^ b) hc_g hc_pow).mul hc_d).continuousWithinAt
  refine hdom.mono_fun' (aestronglyMeasurable_uIoc_of_continuousOn_Ioo hcont) ?_
  filter_upwards [ae_restrict_uIoc_mem_Ioo] with x hx
  have hxb_in : x ^ b ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hx.1 b, Real.rpow_lt_one hx.1.le hx.2 hb_pos⟩
  have hg_ub := abs_gFun_le (α := α) hxb_in
  have hx_pow_le1 : x ^ (b - 1) ≤ 1 := by
    calc x ^ (b - 1) ≤ (1 : ℝ) ^ (b - 1) :=
          Real.rpow_le_rpow hx.1.le hx.2.le (by linarith)
      _ = 1 := Real.one_rpow _
  have hbx_nn : 0 ≤ b * x ^ (b - 1) := by
    have : 0 < x ^ (b - 1) := Real.rpow_pos_of_pos hx.1 (b - 1)
    positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbx_nn]
  have hpow_combine : (x ^ b) ^ (α - 1) * x ^ (b - 1) = x ^ (b * α - 1) := by
    rw [← Real.rpow_mul hx.1.le, ← Real.rpow_add hx.1]
    congr 1
    ring
  have hsb_nn : 0 ≤ 2 + slopeBound (α - 1) := by dsimp [slopeBound]; positivity
  calc |gFun α (x ^ b)| * (b * x ^ (b - 1))
      ≤ ((2 + slopeBound (α - 1)) + 2 * (x ^ b) ^ (α - 1)) * (b * x ^ (b - 1)) :=
        mul_le_mul_of_nonneg_right hg_ub hbx_nn
    _ = b * (2 + slopeBound (α - 1)) * x ^ (b - 1) +
        2 * b * ((x ^ b) ^ (α - 1) * x ^ (b - 1)) := by ring
    _ = b * (2 + slopeBound (α - 1)) * x ^ (b - 1) + 2 * b * x ^ (b * α - 1) := by
        rw [hpow_combine]
    _ ≤ b * (2 + slopeBound (α - 1)) * 1 + 2 * b * x ^ (b * α - 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hx_pow_le1 (mul_nonneg hb_pos.le hsb_nn)]
    _ = b * (2 + slopeBound (α - 1)) + 2 * b * x ^ (b * α - 1) := by ring

private lemma integral_gFun_comp_rpow (α : ℝ) {b : ℝ} (hb : 1 < b) :
    (∫ x in (0 : ℝ)..1, gFun α (x ^ b) * (b * x ^ (b - 1))) = gaussI α := by
  have hb_pos : 0 < b := by linarith
  have hf_cont : ContinuousOn (fun x : ℝ => x ^ b) (Set.uIcc 0 1) :=
    ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr hb_pos.le)
  have hff' : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (fun u : ℝ => u ^ b) (b * x ^ (b - 1)) x := by
    intro x hx
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    simpa using Real.hasDerivAt_rpow_const (x := x) (p := b) (Or.inl hx.1.ne')
  have hf'_nn : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ b * x ^ (b - 1) := by
    intro x hx
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    have : 0 < x ^ (b - 1) := Real.rpow_pos_of_pos hx.1 (b - 1)
    positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := gFun α) hf_cont hff' hf'_nn
  simpa [Function.comp, Real.zero_rpow hb_pos.ne', Real.one_rpow, gaussI] using hsub

private lemma gaussI_one : gaussI 1 = 0 := by
  dsimp [gaussI, gFun]
  simp

private lemma gaussI_add_one {α : ℝ} (hα : 0 < α) :
    gaussI (α + 1) = gaussI α + 1 / α := by
  have hi1 := intervalIntegrable_gFun (by linarith : 0 < α + 1)
  have hi0 := intervalIntegrable_gFun hα
  have h_sub : gaussI (α + 1) - gaussI α = ∫ x in (0 : ℝ)..1, x ^ (α - 1) := by
    dsimp [gaussI]
    rw [← intervalIntegral.integral_sub hi1 hi0]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_mem_Ioo] with x hx_imp
    intro hmem
    have hx := hx_imp hmem
    have h1x_ne : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    dsimp [gFun]
    have hexp : α + 1 - 1 = (α - 1) + 1 := by ring
    rw [hexp, Real.rpow_add hx.1, Real.rpow_one]
    field_simp [h1x_ne]
    ring
  have h_rpow : (∫ x in (0 : ℝ)..1, x ^ (α - 1)) = 1 / α := by
    rw [integral_rpow (Or.inl (by linarith))]
    have hα_ne : α ≠ 0 := hα.ne'
    have he : α - 1 + 1 = α := by ring
    rw [he, Real.one_rpow, Real.zero_rpow hα_ne]
    ring
  linarith

private lemma gaussI_mono {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    gaussI α ≤ gaussI β := by
  have hiα := intervalIntegrable_gFun hα
  have hiβ := intervalIntegrable_gFun (lt_of_lt_of_le hα hαβ)
  dsimp [gaussI]
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one hiα hiβ ?_
  filter_upwards [ae_restrict_Icc_mem_Ioo] with x hx
  dsimp [gFun]
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hpow : x ^ (β - 1) ≤ x ^ (α - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith)
  exact div_le_div_of_nonneg_right (by linarith) h1x_pos.le

private lemma gaussI_nat (n : ℕ) : gaussI ((n : ℝ) + 1) = (harmonic n : ℝ) := by
  induction n with
  | zero =>
    simp [gaussI_one]
  | succ n ih =>
    push_cast
    rw [show (n : ℝ) + 1 + 1 = ((n : ℝ) + 1) + 1 by ring]
    rw [gaussI_add_one (by positivity), ih, harmonic_succ]
    push_cast
    ring

private lemma gaussI_sub_log_tendsto :
    Filter.Tendsto (fun α : ℝ => gaussI α - Real.log α)
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  -- Helper sequences on ℕ: m ↦ harmonic m - log (m + 2) and m ↦ harmonic (m + 1) - log (m + 1)
  have h_upper_seq : Filter.Tendsto
      (fun m : ℕ => (harmonic (m + 1) : ℝ) - Real.log ((m : ℝ) + 1))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have h := Real.tendsto_harmonic_sub_log.comp (Filter.tendsto_add_atTop_nat 1)
    exact h.congr (fun m => by dsimp [Function.comp]; push_cast; rfl)
  have h_lower_seq : Filter.Tendsto
      (fun m : ℕ => (harmonic m : ℝ) - Real.log ((m : ℝ) + 2))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have h1 := Real.tendsto_harmonic_sub_log_add_one
    have h_rat : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 2) / ((m : ℝ) + 1))
        Filter.atTop (nhds 1) := by
      have h_inv : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
        have ht : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
        exact ht.inv_tendsto_atTop.congr (fun _ => inv_eq_one_div _)
      have h_add : Filter.Tendsto (fun m : ℕ => 1 + 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add h_inv
      refine h_add.congr (fun m => ?_)
      have hne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring
    have h_log : Filter.Tendsto (fun m : ℕ => Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h_rat
      rwa [Real.log_one] at h
    have h_sub := h1.sub h_log
    rw [sub_zero] at h_sub
    refine h_sub.congr (fun m => ?_)
    have h1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [Real.log_div h2_pos.ne' h1_pos.ne']
    ring
  let mOf : ℝ → ℕ := fun α => Nat.floor α - 1
  have hm_tendsto : Filter.Tendsto mOf Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨((b + 1 : ℕ) : ℝ), fun α hα => ?_⟩
    have hf : b + 1 ≤ Nat.floor α := Nat.le_floor hα
    dsimp [mOf]
    omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h_lower_seq.comp hm_tendsto) (h_upper_seq.comp hm_tendsto) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with α hα
    dsimp [Function.comp, mOf]
    have hα0 : 0 ≤ α := by linarith
    have hfl_ge2 : 2 ≤ Nat.floor α := Nat.le_floor (by norm_num; exact hα)
    have hm_eq : ((Nat.floor α - 1 : ℕ) : ℝ) + 1 = (Nat.floor α : ℝ) := by
      have hk : (Nat.floor α - 1) + 1 = Nat.floor α := by omega
      exact_mod_cast hk
    have hm_eq2 : ((Nat.floor α - 1 : ℕ) : ℝ) + 2 = (Nat.floor α : ℝ) + 1 := by
      linarith
    have h_lo_α : ((Nat.floor α - 1 : ℕ) : ℝ) + 1 ≤ α := by
      rw [hm_eq]
      exact Nat.floor_le hα0
    have h_hi_α : α ≤ ((Nat.floor α - 1 : ℕ) : ℝ) + 2 := by
      rw [hm_eq2]
      exact (Nat.lt_floor_add_one α).le
    have hI : (harmonic (Nat.floor α - 1) : ℝ) ≤ gaussI α := by
      rw [← gaussI_nat (Nat.floor α - 1)]
      exact gaussI_mono (by positivity) h_lo_α
    have hL : Real.log α ≤ Real.log (((Nat.floor α - 1 : ℕ) : ℝ) + 2) :=
      Real.log_le_log (by linarith) h_hi_α
    linarith
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with α hα
    dsimp [Function.comp, mOf]
    have hα0 : 0 ≤ α := by linarith
    have hfl_ge2 : 2 ≤ Nat.floor α := Nat.le_floor (by norm_num; exact hα)
    have hm_eq : ((Nat.floor α - 1 : ℕ) : ℝ) + 1 = (Nat.floor α : ℝ) := by
      have hk : (Nat.floor α - 1) + 1 = Nat.floor α := by omega
      exact_mod_cast hk
    have hm_succ : ((Nat.floor α - 1 + 1 : ℕ) : ℝ) + 1 = (Nat.floor α : ℝ) + 1 := by
      have hk : Nat.floor α - 1 + 1 = Nat.floor α := by omega
      push_cast [hk]
      ring
    have h_lo_α : ((Nat.floor α - 1 : ℕ) : ℝ) + 1 ≤ α := by
      rw [hm_eq]
      exact Nat.floor_le hα0
    have h_hi_α : α ≤ ((Nat.floor α - 1 + 1 : ℕ) : ℝ) + 1 := by
      rw [hm_succ]
      exact (Nat.lt_floor_add_one α).le
    have hI : gaussI α ≤ (harmonic (Nat.floor α - 1 + 1) : ℝ) := by
      rw [← gaussI_nat (Nat.floor α - 1 + 1)]
      exact gaussI_mono (by linarith) h_hi_α
    have hL : Real.log (((Nat.floor α - 1 : ℕ) : ℝ) + 1) ≤ Real.log α :=
      Real.log_le_log (by positivity) h_lo_α
    linarith

private lemma gaussI_eq_logDeriv_Gamma_add_gamma {z : ℝ} (hz : 0 < z) :
    gaussI z = logDeriv Real.Gamma z + Real.eulerMascheroniConstant := by
  let f : ℝ → ℝ := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Set.Ioi 0) f := Real.convexOn_log_Gamma
  have h_rec : ∀ u : ℝ, 0 < u → f (u + 1) = f u + Real.log u := by
    intro u hu
    simp only [f, Function.comp_apply, Real.Gamma_add_one hu.ne',
      Real.log_mul hu.ne' (Real.Gamma_pos_of_pos hu).ne', add_comm]
  have hder : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ f u := by
    intro u hu
    refine (Real.differentiableAt_Gamma (fun m => ?_)).log (Real.Gamma_ne_zero (fun m => ?_))
    · linarith [Nat.cast_nonneg (α := ℝ) m]
    · linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlogDeriv_eq : ∀ u : ℝ, 0 < u → logDeriv Real.Gamma u = deriv f u := by
    intro u hu
    rw [logDeriv_apply]
    have hd : DifferentiableAt ℝ Real.Gamma u :=
      Real.differentiableAt_Gamma (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m])
    dsimp [f]
    exact (deriv.log hd (Real.Gamma_pos_of_pos hu).ne').symm
  have hder_rec : ∀ u : ℝ, 0 < u → deriv f (u + 1) = deriv f u + 1 / u := by
    intro u hu
    rw [← deriv_comp_add_const, one_div, ← Real.deriv_log,
      ← deriv_add (hder u hu) (Real.differentiableAt_log hu.ne')]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [eventually_gt_nhds hu] with y hy using h_rec y hy
  have hdiff_inv : ∀ M : ℕ,
      gaussI (z + (M : ℝ)) - deriv f (z + (M : ℝ)) = gaussI z - deriv f z := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      push_cast
      rw [show z + ((M : ℝ) + 1) = (z + (M : ℝ)) + 1 by ring]
      have hzM : 0 < z + (M : ℝ) := by positivity
      rw [gaussI_add_one hzM, hder_rec (z + (M : ℝ)) hzM]
      linarith
  have hderiv_bounds : ∀ M : ℕ, 2 ≤ M →
      Real.log (z + (M : ℝ) - 1) ≤ deriv f (z + (M : ℝ)) ∧
        deriv f (z + (M : ℝ)) ≤ Real.log (z + (M : ℝ)) := by
    intro M hM
    have hM1 : (1 : ℝ) < z + (M : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hu_prev : 0 < z + (M : ℝ) - 1 := by linarith
    have hu_curr : 0 < z + (M : ℝ) := by linarith
    have hu_next : 0 < z + (M : ℝ) + 1 := by linarith
    constructor
    · refine (le_of_eq ?_).trans
        (hc.slope_le_deriv hu_prev hu_curr (by linarith) (hder _ hu_curr))
      have hrec_prev := h_rec (z + (M : ℝ) - 1) hu_prev
      rw [show z + (M : ℝ) - 1 + 1 = z + (M : ℝ) by ring] at hrec_prev
      rw [slope_def_field, hrec_prev]
      ring
    · refine (hc.deriv_le_slope hu_curr hu_next (by linarith) (hder _ hu_curr)).trans
        (le_of_eq ?_)
      rw [slope_def_field, show z + (M : ℝ) + 1 - (z + (M : ℝ)) = 1 by ring, div_one,
        h_rec _ hu_curr, add_sub_cancel_left]
  have hpsi_sub_log : Filter.Tendsto
      (fun M : ℕ => deriv f (z + (M : ℝ)) - Real.log (z + (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have hlo_t : Filter.Tendsto
        (fun M : ℕ => Real.log ((z + (M : ℝ) - 1) / (z + (M : ℝ))))
        Filter.atTop (nhds 0) := by
      have h_inv : Filter.Tendsto (fun M : ℕ => 1 / (z + (M : ℝ))) Filter.atTop (nhds 0) := by
        have ht : Filter.Tendsto (fun M : ℕ => z + (M : ℝ)) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_left Filter.atTop z tendsto_natCast_atTop_atTop
        exact ht.inv_tendsto_atTop.congr (fun _ => inv_eq_one_div _)
      have hq : Filter.Tendsto (fun M : ℕ => (z + (M : ℝ) - 1) / (z + (M : ℝ)))
          Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun M : ℕ => 1 - 1 / (z + (M : ℝ))) Filter.atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_inv
        refine h1.congr (fun M => ?_)
        have hne : z + (M : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
      rwa [Real.log_one] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
      have ⟨h1, _⟩ := hderiv_bounds M hM
      have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hp1 : 0 < z + (M : ℝ) - 1 := by linarith
      have hp2 : 0 < z + (M : ℝ) := by linarith
      rw [Real.log_div hp1.ne' hp2.ne']
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
      have ⟨_, h2⟩ := hderiv_bounds M hM
      linarith
  have hI_sub_log : Filter.Tendsto
      (fun M : ℕ => gaussI (z + (M : ℝ)) - Real.log (z + (M : ℝ)))
      Filter.atTop (nhds Real.eulerMascheroniConstant) :=
    gaussI_sub_log_tendsto.comp
      (Filter.tendsto_atTop_add_const_left Filter.atTop z tendsto_natCast_atTop_atTop)
  have hconst_tendsto : Filter.Tendsto
      (fun _ : ℕ => gaussI z - deriv f z)
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have hsub := hI_sub_log.sub hpsi_sub_log
    rw [sub_zero] at hsub
    refine hsub.congr (fun M => ?_)
    have hinv := hdiff_inv M
    linarith
  have heq : gaussI z - deriv f z = Real.eulerMascheroniConstant :=
    tendsto_nhds_unique tendsto_const_nhds hconst_tendsto
  rw [hlogDeriv_eq z hz]
  linarith

private lemma exp_neg_le_inv_sqrt {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 1 / Real.sqrt u := by
  have h1 : u ≤ Real.exp (2 * u) := by
    have h := Real.add_one_le_exp (2 * u)
    linarith
  have hsq : Real.sqrt u ≤ Real.exp u := by
    rw [Real.sqrt_le_left (Real.exp_pos u).le]
    calc u ≤ Real.exp (2 * u) := h1
      _ = Real.exp u ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.sqrt_pos.mpr hu) hsq

private lemma bernoulli_pow_ge {b : ℝ} (hb : 1 < b) (k : ℕ) :
    1 + (k : ℝ) * (b - 1) ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have hb0 : 0 ≤ b - 1 := by linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc 1 + ((k : ℝ) + 1) * (b - 1)
        = (1 + (k : ℝ) * (b - 1)) * b - (k : ℝ) * (b - 1) ^ 2 := by ring
      _ ≤ (1 + (k : ℝ) * (b - 1)) * b := by
          nlinarith [sq_nonneg (b - 1)]
      _ ≤ b ^ k * b := mul_le_mul_of_nonneg_right ih (by linarith)

private lemma summable_and_tsum_bounds {a b x : ℝ} (ha : 0 < a) (hb : 1 < b)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ => x ^ (a * b ^ k)) ∧
    (∑' k : ℕ, x ^ (a * b ^ k)) ≤ x ^ a / (1 - x ^ (a * (b - 1))) ∧
    (∑' k : ℕ, x ^ (a * b ^ k)) ≤
      (1 / (Real.sqrt a * (1 - 1 / Real.sqrt b))) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
  have hab_pos : 0 < a * (b - 1) := mul_pos ha (by linarith)
  let r1 : ℝ := x ^ (a * (b - 1))
  have hr1_pos : 0 < r1 := Real.rpow_pos_of_pos hx.1 _
  have hr1_lt1 : r1 < 1 := Real.rpow_lt_one hx.1.le hx.2 hab_pos
  have hterm_le1 : ∀ k : ℕ, x ^ (a * b ^ k) ≤ x ^ a * r1 ^ k := by
    intro k
    have hexp : a + (k : ℝ) * (a * (b - 1)) ≤ a * b ^ k := by
      have hbern := bernoulli_pow_ge hb k
      nlinarith
    calc x ^ (a * b ^ k)
        ≤ x ^ (a + (k : ℝ) * (a * (b - 1))) :=
          Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hexp
      _ = x ^ a * x ^ ((k : ℝ) * (a * (b - 1))) := Real.rpow_add hx.1 _ _
      _ = x ^ a * r1 ^ k := by
          dsimp [r1]
          rw [← Real.rpow_natCast r1 k, ← Real.rpow_mul hx.1.le]
          ring_nf
  have hgeom1 : Summable (fun k : ℕ => x ^ a * r1 ^ k) :=
    (summable_geometric_of_lt_one hr1_pos.le hr1_lt1).mul_left (x ^ a)
  have hsum : Summable (fun k : ℕ => x ^ (a * b ^ k)) :=
    Summable.of_nonneg_of_le (fun k => (Real.rpow_pos_of_pos hx.1 _).le) hterm_le1 hgeom1
  have htsum1 : (∑' k : ℕ, x ^ (a * b ^ k)) ≤ x ^ a / (1 - r1) := by
    calc (∑' k : ℕ, x ^ (a * b ^ k))
        ≤ ∑' k : ℕ, x ^ a * r1 ^ k := Summable.tsum_le_tsum hterm_le1 hsum hgeom1
      _ = x ^ a * (∑' k : ℕ, r1 ^ k) := tsum_mul_left
      _ = x ^ a * (1 - r1)⁻¹ := by rw [tsum_geometric_of_lt_one hr1_pos.le hr1_lt1]
      _ = x ^ a / (1 - r1) := by ring
  -- Second bound near x = 1
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hsqrt_b_gt1 : 1 < Real.sqrt b := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  let r2 : ℝ := 1 / Real.sqrt b
  have hr2_pos : 0 < r2 := by dsimp [r2]; positivity
  have hr2_lt1 : r2 < 1 := by
    dsimp [r2]
    rw [div_lt_one (by linarith)]
    exact hsqrt_b_gt1
  have hterm_le2 : ∀ k : ℕ, x ^ (a * b ^ k) ≤
      (1 / Real.sqrt a * (1 - x) ^ (-(1 / 2 : ℝ))) * r2 ^ k := by
    intro k
    have hbk_pos : 0 < b ^ k := pow_pos (by linarith) k
    have hu_pos : 0 < a * b ^ k * (1 - x) := by positivity
    have hlog_le : Real.log x ≤ -(1 - x) := by
      have h := Real.log_le_sub_one_of_pos hx.1
      linarith
    have hexp_le : Real.exp (Real.log x * (a * b ^ k)) ≤
        Real.exp (-(a * b ^ k * (1 - x))) := by
      apply Real.exp_le_exp.mpr
      have habk_pos : 0 < a * b ^ k := by positivity
      nlinarith
    rw [Real.rpow_def_of_pos hx.1]
    calc Real.exp (Real.log x * (a * b ^ k))
        ≤ Real.exp (-(a * b ^ k * (1 - x))) := hexp_le
      _ ≤ 1 / Real.sqrt (a * b ^ k * (1 - x)) := exp_neg_le_inv_sqrt hu_pos
      _ = (1 / Real.sqrt a * (1 - x) ^ (-(1 / 2 : ℝ))) * r2 ^ k := by
          have hsqrt_bk : Real.sqrt (b ^ k) = Real.sqrt b ^ k := by
            clear hbk_pos hu_pos hexp_le
            induction k with
            | zero => simp
            | succ m ihm =>
              rw [pow_succ, Real.sqrt_mul (pow_nonneg (by linarith : 0 ≤ b) m), ihm, pow_succ]
          rw [Real.sqrt_mul (mul_nonneg ha.le hbk_pos.le), Real.sqrt_mul ha.le, hsqrt_bk]
          have h1x_rpow : 1 / Real.sqrt (1 - x) = (1 - x) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h1x_pos.le]
          dsimp [r2]
          rw [one_div_pow, ← h1x_rpow]
          have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
          have hsb : Real.sqrt b ^ k ≠ 0 := pow_ne_zero k (by linarith)
          have hsx : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr h1x_pos).ne'
          field_simp [hsa, hsb, hsx]
  have hgeom2 : Summable (fun k : ℕ => (1 / Real.sqrt a * (1 - x) ^ (-(1 / 2 : ℝ))) * r2 ^ k) :=
    (summable_geometric_of_lt_one hr2_pos.le hr2_lt1).mul_left _
  have htsum2 : (∑' k : ℕ, x ^ (a * b ^ k)) ≤
      (1 / (Real.sqrt a * (1 - r2))) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    calc (∑' k : ℕ, x ^ (a * b ^ k))
        ≤ ∑' k : ℕ, (1 / Real.sqrt a * (1 - x) ^ (-(1 / 2 : ℝ))) * r2 ^ k :=
          Summable.tsum_le_tsum hterm_le2 hsum hgeom2
      _ = (1 / Real.sqrt a * (1 - x) ^ (-(1 / 2 : ℝ))) * (∑' k : ℕ, r2 ^ k) := tsum_mul_left
      _ = (1 / Real.sqrt a * (1 - x) ^ (-(1 / 2 : ℝ))) * (1 - r2)⁻¹ := by
          rw [tsum_geometric_of_lt_one hr2_pos.le hr2_lt1]
      _ = (1 / (Real.sqrt a * (1 - r2))) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
          have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
          have hsr : 1 - r2 ≠ 0 := (sub_pos.mpr hr2_lt1).ne'
          field_simp [hsa, hsr]
  exact ⟨hsum, htsum1, htsum2⟩

private noncomputable def wKernel (b c x : ℝ) : ℝ :=
  x ^ (c - 1) / (1 - x) - b * x ^ (b * c - 1) / (1 - x ^ b)

private lemma term_decomp {a b c x : ℝ} (hb : 1 < b) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    wKernel b c x * x ^ (a * b ^ k) =
      h0 b x - gFun (c + a / b * b ^ (k + 1)) x +
        gFun (c + a / b * b ^ k) (x ^ b) * (b * x ^ (b - 1)) := by
  have hb_ne : b ≠ 0 := by linarith
  have h1x_ne : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have ⟨hlo, _⟩ := one_sub_rpow_bounds hb hx
  have hxb_pos : 0 < x ^ (b - 1) := Real.rpow_pos_of_pos hx.1 (b - 1)
  have h1xb_ne : 1 - x ^ b ≠ 0 :=
    (lt_of_lt_of_le (by have : 0 < 1 - x := sub_pos.mpr hx.2; positivity) hlo).ne'
  dsimp [wKernel, h0, gFun]
  have he1 : x ^ (c - 1) * x ^ (a * b ^ k) = x ^ (c + a / b * b ^ (k + 1) - 1) := by
    rw [← Real.rpow_add hx.1]
    congr 1
    rw [pow_succ]
    field_simp [hb_ne]
    ring
  have he2 : (x ^ b) ^ (c + a / b * b ^ k - 1) * x ^ (b - 1) =
      x ^ (b * c - 1) * x ^ (a * b ^ k) := by
    rw [← Real.rpow_mul hx.1.le, ← Real.rpow_add hx.1, ← Real.rpow_add hx.1]
    congr 1
    field_simp [hb_ne]
    ring
  have h_num1 : x ^ (c - 1) / (1 - x) * x ^ (a * b ^ k) =
      x ^ (c + a / b * b ^ (k + 1) - 1) / (1 - x) := by
    rw [div_mul_eq_mul_div, he1]
  have h_num2 : (1 - (x ^ b) ^ (c + a / b * b ^ k - 1)) / (1 - x ^ b) * (b * x ^ (b - 1)) =
      (b * x ^ (b - 1) - b * (x ^ (b * c - 1) * x ^ (a * b ^ k))) / (1 - x ^ b) := by
    rw [div_mul_eq_mul_div]
    congr 1
    calc (1 - (x ^ b) ^ (c + a / b * b ^ k - 1)) * (b * x ^ (b - 1))
        = b * x ^ (b - 1) - b * ((x ^ b) ^ (c + a / b * b ^ k - 1) * x ^ (b - 1)) := by ring
      _ = b * x ^ (b - 1) - b * (x ^ (b * c - 1) * x ^ (a * b ^ k)) := by rw [he2]
  rw [sub_mul, h_num1, h_num2]
  field_simp [h1x_ne, h1xb_ne]
  ring

private lemma wKernel_eq_at_zero {b c x : ℝ} (hb : 1 < b) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    wKernel b c x = h0 b x - gFun c x + gFun c (x ^ b) * (b * x ^ (b - 1)) := by
  have h := term_decomp (a := 0) (b := b) (c := c) hb hx 0
  simpa [Real.rpow_zero] using h

private lemma intervalIntegrable_term {a b c : ℝ} (ha : 0 < a) (hb : 1 < b) (hc : 0 < c)
    (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => wKernel b c x * x ^ (a * b ^ k)) volume 0 1 := by
  have hb_pos : 0 < b := by linarith
  have hα1 : 0 < c + a / b * b ^ (k + 1) := by positivity
  have hα0 : 0 < c + a / b * b ^ k := by positivity
  have hint_rhs : IntervalIntegrable
      (fun x : ℝ => h0 b x - gFun (c + a / b * b ^ (k + 1)) x +
        gFun (c + a / b * b ^ k) (x ^ b) * (b * x ^ (b - 1))) volume 0 1 :=
    ((intervalIntegrable_h0 hb).sub (intervalIntegrable_gFun hα1)).add
      (intervalIntegrable_gFun_comp_rpow hα0 hb)
  refine hint_rhs.congr_ae ?_
  filter_upwards [ae_restrict_uIoc_mem_Ioo] with x hx
  exact (term_decomp hb hx k).symm

private lemma integral_term {a b c : ℝ} (ha : 0 < a) (hb : 1 < b) (hc : 0 < c) (k : ℕ) :
    (∫ x in (0 : ℝ)..1, wKernel b c x * x ^ (a * b ^ k)) =
      Real.log b - gaussI (c + a / b * b ^ (k + 1)) + gaussI (c + a / b * b ^ k) := by
  have hb_pos : 0 < b := by linarith
  have hα1 : 0 < c + a / b * b ^ (k + 1) := by positivity
  have hα0 : 0 < c + a / b * b ^ k := by positivity
  have hi_h0 := intervalIntegrable_h0 hb
  have hi_g1 := intervalIntegrable_gFun hα1
  have hi_g0 := intervalIntegrable_gFun_comp_rpow hα0 hb
  have hcongr : (∫ x in (0 : ℝ)..1, wKernel b c x * x ^ (a * b ^ k)) =
      ∫ x in (0 : ℝ)..1, (h0 b x - gFun (c + a / b * b ^ (k + 1)) x +
        gFun (c + a / b * b ^ k) (x ^ b) * (b * x ^ (b - 1))) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_mem_Ioo] with x hx_imp hmem
    exact term_decomp hb (hx_imp hmem) k
  rw [hcongr, intervalIntegral.integral_add (hi_h0.sub hi_g1) hi_g0,
    intervalIntegral.integral_sub hi_h0 hi_g1,
    integral_h0 hb, integral_gFun_comp_rpow _ hb]
  rfl

private lemma integral_partial_sum {a b c : ℝ} (ha : 0 < a) (hb : 1 < b) (hc : 0 < c) (N : ℕ) :
    (∫ x in (0 : ℝ)..1, wKernel b c x * ∑ k ∈ Finset.range N, x ^ (a * b ^ k)) =
      (N : ℝ) * Real.log b + gaussI (a / b + c) - gaussI (c + a / b * b ^ N) := by
  induction N with
  | zero =>
    simp [add_comm]
  | succ N ih =>
    have hsplit : (fun x : ℝ => wKernel b c x * ∑ k ∈ Finset.range (N + 1), x ^ (a * b ^ k)) =
        (fun x : ℝ => wKernel b c x * ∑ k ∈ Finset.range N, x ^ (a * b ^ k) +
          wKernel b c x * x ^ (a * b ^ N)) := by
      ext x
      rw [Finset.sum_range_succ, mul_add]
    have hi_sum : IntervalIntegrable
        (fun x : ℝ => wKernel b c x * ∑ k ∈ Finset.range N, x ^ (a * b ^ k)) volume 0 1 := by
      clear ih hsplit
      induction N with
      | zero => simp
      | succ m ihm =>
        have hstep : (fun x : ℝ => wKernel b c x * ∑ k ∈ Finset.range (m + 1), x ^ (a * b ^ k)) =
            (fun x : ℝ => wKernel b c x * ∑ k ∈ Finset.range m, x ^ (a * b ^ k) +
              wKernel b c x * x ^ (a * b ^ m)) := by
          ext x; rw [Finset.sum_range_succ, mul_add]
        rw [hstep]
        exact ihm.add (intervalIntegrable_term ha hb hc m)
    have hi_last := intervalIntegrable_term ha hb hc N
    rw [hsplit, intervalIntegral.integral_add hi_sum hi_last, ih, integral_term ha hb hc N]
    push_cast
    ring

end Entry622Helpers

theorem solution (a b c : ℝ) (ha : 0 < a) (hb : 1 < b) (hc : 0 < c) :
    IntervalIntegrable
        (fun x : ℝ =>
          (x ^ (c - 1) / (1 - x) - b * x ^ (b * c - 1) / (1 - x ^ b))
            * ∑' k : ℕ, x ^ (a * b ^ k))
        MeasureTheory.volume 0 1 ∧
      (∫ x in (0 : ℝ)..1,
          (x ^ (c - 1) / (1 - x) - b * x ^ (b * c - 1) / (1 - x ^ b))
            * ∑' k : ℕ, x ^ (a * b ^ k))
        = logDeriv Real.Gamma (a / b + c) - Real.log (a / b) := by
  have hb_pos : 0 < b := by linarith
  have hab_pos : 0 < a * (b - 1) := mul_pos ha (by linarith)
  have hsqrt_b_gt1 : 1 < Real.sqrt b := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  let δ0 : ℝ := 1 - (1 / 2 : ℝ) ^ (a * (b - 1))
  have hδ0_pos : 0 < δ0 := by
    dsimp [δ0]
    have : (1 / 2 : ℝ) ^ (a * (b - 1)) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hab_pos
    linarith
  let r2 : ℝ := 1 / Real.sqrt b
  have hr2_lt1 : r2 < 1 := by
    dsimp [r2]; rw [div_lt_one (by linarith)]; exact hsqrt_b_gt1
  let MW : ℝ := h0Bound b + slopeBound (c - 1) +
      b * (2 + slopeBound (c - 1)) + 2 * b * Real.exp (|b * c - 1| * Real.log 2)
  have hMW_nn : 0 ≤ MW := by
    dsimp [MW, h0Bound, slopeBound]
    positivity
  let C1 : ℝ := 2 / δ0
  let C2 : ℝ := 2 * b / δ0
  let C3 : ℝ := MW / (Real.sqrt a * (1 - r2))
  let dom : ℝ → ℝ := fun x =>
    C1 * x ^ (a + c - 1) + C2 * x ^ (a + b * c - 1) + C3 * (1 - x) ^ (-(1 / 2 : ℝ))
  have hdom_int : IntervalIntegrable dom volume 0 1 := by
    have hi1 : IntervalIntegrable (fun x : ℝ => C1 * x ^ (a + c - 1)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C1
    have hi2 : IntervalIntegrable (fun x : ℝ => C2 * x ^ (a + b * c - 1)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by nlinarith)).const_mul C2
    have hi3_base : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 1 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hi3_sub : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
      simpa using hi3_base.comp_sub_left 1
    exact (hi1.add hi2).add (hi3_sub.const_mul C3)
  -- Pointwise domination of |wKernel b c x| * (∑' k, x ^ (a * b ^ k)) by dom x on Ioo 0 1
  have hW_tsum_le : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |wKernel b c x| * (∑' k : ℕ, x ^ (a * b ^ k)) ≤ dom x := by
    intro x hx
    have ⟨_, hts1, hts2⟩ := summable_and_tsum_bounds ha hb hx
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
    have hC1_nn : 0 ≤ C1 * x ^ (a + c - 1) := by
      dsimp [C1]; have := Real.rpow_pos_of_pos hx.1 (a + c - 1); positivity
    have hC2_nn : 0 ≤ C2 * x ^ (a + b * c - 1) := by
      dsimp [C2]; have := Real.rpow_pos_of_pos hx.1 (a + b * c - 1); positivity
    have hC3_nn : 0 ≤ C3 * (1 - x) ^ (-(1 / 2 : ℝ)) := by
      dsimp [C3]
      have : 0 < 1 - r2 := sub_pos.mpr hr2_lt1
      have : 0 < (1 - x) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1x_pos _
      positivity
    by_cases hhalf : x ≤ 1 / 2
    · have h1xb_ge : 1 / 2 ≤ 1 - x ^ b := by
        have hxb_le : x ^ b ≤ 1 / 2 := by
          calc x ^ b ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hb.le
            _ = x := Real.rpow_one x
            _ ≤ 1 / 2 := hhalf
        linarith
      have hW_ub : |wKernel b c x| ≤ 2 * x ^ (c - 1) + 2 * b * x ^ (b * c - 1) := by
        dsimp [wKernel]
        have ht := abs_sub (x ^ (c - 1) / (1 - x)) (b * x ^ (b * c - 1) / (1 - x ^ b))
        have hxc_pos : 0 < x ^ (c - 1) := Real.rpow_pos_of_pos hx.1 _
        have hxbc_pos : 0 < x ^ (b * c - 1) := Real.rpow_pos_of_pos hx.1 _
        rw [abs_of_pos (div_pos hxc_pos h1x_pos),
          abs_of_pos (div_pos (mul_pos hb_pos hxbc_pos) (by linarith))] at ht
        have hd1 : x ^ (c - 1) / (1 - x) ≤ 2 * x ^ (c - 1) := by
          rw [div_le_iff₀ h1x_pos]; nlinarith
        have hd2 : b * x ^ (b * c - 1) / (1 - x ^ b) ≤ 2 * b * x ^ (b * c - 1) := by
          have hbx_pos : 0 < b * x ^ (b * c - 1) := mul_pos hb_pos hxbc_pos
          rw [div_le_iff₀ (by linarith)]; nlinarith
        linarith
      have hr1_le : 1 - x ^ (a * (b - 1)) ≥ δ0 := by
        dsimp [δ0]
        have : x ^ (a * (b - 1)) ≤ (1 / 2 : ℝ) ^ (a * (b - 1)) :=
          Real.rpow_le_rpow hx.1.le hhalf hab_pos.le
        linarith
      have hts_half : (∑' k : ℕ, x ^ (a * b ^ k)) ≤ x ^ a / δ0 := by
        calc (∑' k : ℕ, x ^ (a * b ^ k))
            ≤ x ^ a / (1 - x ^ (a * (b - 1))) := hts1
          _ ≤ x ^ a / δ0 := div_le_div_of_nonneg_left
              (Real.rpow_pos_of_pos hx.1 a).le hδ0_pos hr1_le
      have hts_nn : 0 ≤ ∑' k : ℕ, x ^ (a * b ^ k) :=
        tsum_nonneg (fun k => (Real.rpow_pos_of_pos hx.1 _).le)
      have hprod : |wKernel b c x| * (∑' k : ℕ, x ^ (a * b ^ k)) ≤
          (2 * x ^ (c - 1) + 2 * b * x ^ (b * c - 1)) * (x ^ a / δ0) :=
        mul_le_mul hW_ub hts_half hts_nn (by
          have := Real.rpow_pos_of_pos hx.1 (c - 1)
          have := Real.rpow_pos_of_pos hx.1 (b * c - 1)
          positivity)
      have hexp1 : x ^ (c - 1) * x ^ a = x ^ (a + c - 1) := by
        rw [← Real.rpow_add hx.1]; congr 1; ring
      have hexp2 : x ^ (b * c - 1) * x ^ a = x ^ (a + b * c - 1) := by
        rw [← Real.rpow_add hx.1]; congr 1; ring
      have hrew : (2 * x ^ (c - 1) + 2 * b * x ^ (b * c - 1)) * (x ^ a / δ0) =
          C1 * x ^ (a + c - 1) + C2 * x ^ (a + b * c - 1) := by
        dsimp [C1, C2]
        calc (2 * x ^ (c - 1) + 2 * b * x ^ (b * c - 1)) * (x ^ a / δ0)
            = (2 / δ0) * (x ^ (c - 1) * x ^ a) + (2 * b / δ0) * (x ^ (b * c - 1) * x ^ a) := by
                ring
          _ = (2 / δ0) * x ^ (a + c - 1) + (2 * b / δ0) * x ^ (a + b * c - 1) := by
                rw [hexp1, hexp2]
      dsimp [dom]
      linarith
    · rw [not_le] at hhalf
      have hW_ub : |wKernel b c x| ≤ MW := by
        rw [wKernel_eq_at_zero hb hx]
        have ⟨h0_nn, h0_ub⟩ := h0_nonneg_and_le hb hx
        have hg1_ub := abs_one_sub_rpow_div_le hhalf.le hx.2 (c - 1)
        have hxb_in : x ^ b ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨Real.rpow_pos_of_pos hx.1 b, Real.rpow_lt_one hx.1.le hx.2 hb_pos⟩
        have hg2_ub := abs_gFun_le (α := c) hxb_in
        have hx_pow_le1 : x ^ (b - 1) ≤ 1 := by
          calc x ^ (b - 1) ≤ (1 : ℝ) ^ (b - 1) :=
                Real.rpow_le_rpow hx.1.le hx.2.le (by linarith)
            _ = 1 := Real.one_rpow _
        have hbx_nn : 0 ≤ b * x ^ (b - 1) := by
          have := Real.rpow_pos_of_pos hx.1 (b - 1); positivity
        have hpow_combine : (x ^ b) ^ (c - 1) * x ^ (b - 1) = x ^ (b * c - 1) := by
          rw [← Real.rpow_mul hx.1.le, ← Real.rpow_add hx.1]; congr 1; ring
        have hxbc_ub : x ^ (b * c - 1) ≤ Real.exp (|b * c - 1| * Real.log 2) :=
          rpow_le_exp_log_two_of_mem_Icc hhalf.le hx.2.le (b * c - 1)
        have h3_ub : |gFun c (x ^ b) * (b * x ^ (b - 1))| ≤
            b * (2 + slopeBound (c - 1)) + 2 * b * Real.exp (|b * c - 1| * Real.log 2) := by
          rw [abs_mul, abs_of_nonneg hbx_nn]
          have hsb_nn : 0 ≤ 2 + slopeBound (c - 1) := by dsimp [slopeBound]; positivity
          calc |gFun c (x ^ b)| * (b * x ^ (b - 1))
              ≤ ((2 + slopeBound (c - 1)) + 2 * (x ^ b) ^ (c - 1)) * (b * x ^ (b - 1)) :=
                mul_le_mul_of_nonneg_right hg2_ub hbx_nn
            _ = b * (2 + slopeBound (c - 1)) * x ^ (b - 1) +
                2 * b * ((x ^ b) ^ (c - 1) * x ^ (b - 1)) := by ring
            _ = b * (2 + slopeBound (c - 1)) * x ^ (b - 1) + 2 * b * x ^ (b * c - 1) := by
                rw [hpow_combine]
            _ ≤ b * (2 + slopeBound (c - 1)) * 1 +
                2 * b * Real.exp (|b * c - 1| * Real.log 2) := by
                nlinarith [mul_le_mul_of_nonneg_left hx_pow_le1 (mul_nonneg hb_pos.le hsb_nn)]
            _ = b * (2 + slopeBound (c - 1)) +
                2 * b * Real.exp (|b * c - 1| * Real.log 2) := by ring
        have ht1 := abs_add_le (h0 b x - gFun c x) (gFun c (x ^ b) * (b * x ^ (b - 1)))
        have ht2 := abs_sub (h0 b x) (gFun c x)
        rw [abs_of_nonneg h0_nn] at ht2
        change |gFun c x| ≤ slopeBound (c - 1) at hg1_ub
        dsimp [MW]
        linarith
      have hts_nn : 0 ≤ ∑' k : ℕ, x ^ (a * b ^ k) :=
        tsum_nonneg (fun k => (Real.rpow_pos_of_pos hx.1 _).le)
      have hprod : |wKernel b c x| * (∑' k : ℕ, x ^ (a * b ^ k)) ≤
          MW * ((1 / (Real.sqrt a * (1 - r2))) * (1 - x) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul hW_ub hts2 hts_nn hMW_nn
      have hrew : MW * ((1 / (Real.sqrt a * (1 - r2))) * (1 - x) ^ (-(1 / 2 : ℝ))) =
          C3 * (1 - x) ^ (-(1 / 2 : ℝ)) := by
        dsimp [C3]; ring
      dsimp [dom]
      linarith
  -- Sequence of partial sums FN N x := wKernel b c x * ∑ k ∈ range N, x ^ (a * b ^ k)
  let FN : ℕ → ℝ → ℝ := fun N x =>
    wKernel b c x * ∑ k ∈ Finset.range N, x ^ (a * b ^ k)
  let F : ℝ → ℝ := fun x =>
    (x ^ (c - 1) / (1 - x) - b * x ^ (b * c - 1) / (1 - x ^ b)) * ∑' k : ℕ, x ^ (a * b ^ k)
  have hFN_cont : ∀ N : ℕ, ContinuousOn (FN N) (Set.Ioo 0 1) := by
    intro N x hx
    have hW_cont : ContinuousAt (wKernel b c) x := by
      have ⟨hlo, _⟩ := one_sub_rpow_bounds hb hx
      have h1x_ne : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      have hxb_pos : 0 < x ^ (b - 1) := Real.rpow_pos_of_pos hx.1 (b - 1)
      have h1xb_ne : 1 - x ^ b ≠ 0 :=
        (lt_of_lt_of_le (by have : 0 < 1 - x := sub_pos.mpr hx.2; positivity) hlo).ne'
      have hc1 : ContinuousAt (fun u : ℝ => u ^ (c - 1) / (1 - u)) x :=
        (ContinuousAt.rpow_const continuousAt_id (Or.inl hx.1.ne')).div
          (continuousAt_const.sub continuousAt_id) h1x_ne
      have hc2 : ContinuousAt (fun u : ℝ => b * u ^ (b * c - 1) / (1 - u ^ b)) x :=
        (continuousAt_const.mul
          (ContinuousAt.rpow_const continuousAt_id (Or.inl hx.1.ne'))).div
          (continuousAt_const.sub (ContinuousAt.rpow_const continuousAt_id (Or.inl hx.1.ne')))
          h1xb_ne
      exact hc1.sub hc2
    have hsum_cont : ContinuousAt (fun u : ℝ => ∑ k ∈ Finset.range N, u ^ (a * b ^ k)) x := by
      induction N with
      | zero => simpa using continuousAt_const
      | succ m ihm =>
        have hstep : (fun u : ℝ => ∑ k ∈ Finset.range (m + 1), u ^ (a * b ^ k)) =
            (fun u : ℝ => (∑ k ∈ Finset.range m, u ^ (a * b ^ k)) + u ^ (a * b ^ m)) := by
          ext u; exact Finset.sum_range_succ _ m
        rw [hstep]
        exact ihm.add (ContinuousAt.rpow_const continuousAt_id (Or.inl hx.1.ne'))
    exact (hW_cont.mul hsum_cont).continuousWithinAt
  have hFN_meas : ∀ N : ℕ,
      AEStronglyMeasurable (FN N) (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    fun N => aestronglyMeasurable_uIoc_of_continuousOn_Ioo (hFN_cont N)
  have hFN_tendsto_pt : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun N : ℕ => FN N x) Filter.atTop (nhds (F x)) := by
    intro x hx
    have ⟨hsum, _, _⟩ := summable_and_tsum_bounds ha hb hx
    exact tendsto_const_nhds.mul hsum.hasSum.tendsto_sum_nat
  have hFN_bound : ∀ N : ℕ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, ‖FN N x‖ ≤ dom x := by
    intro N x hx
    have ⟨hsum, _, _⟩ := summable_and_tsum_bounds ha hb hx
    have hpartial_nn : 0 ≤ ∑ k ∈ Finset.range N, x ^ (a * b ^ k) :=
      Finset.sum_nonneg (fun k _ => (Real.rpow_pos_of_pos hx.1 _).le)
    have hpartial_le : (∑ k ∈ Finset.range N, x ^ (a * b ^ k)) ≤ ∑' k : ℕ, x ^ (a * b ^ k) :=
      hsum.sum_le_tsum (Finset.range N) (fun k _ => (Real.rpow_pos_of_pos hx.1 _).le)
    dsimp [FN]
    rw [abs_mul, abs_of_nonneg hpartial_nn]
    exact le_trans (mul_le_mul_of_nonneg_left hpartial_le (abs_nonneg _)) (hW_tsum_le x hx)
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hFN_meas ?_
    filter_upwards [ae_restrict_uIoc_mem_Ioo] with x hx
    exact hFN_tendsto_pt x hx
  have hF_int : IntervalIntegrable F volume 0 1 := by
    refine hdom_int.mono_fun' hF_meas ?_
    filter_upwards [ae_restrict_uIoc_mem_Ioo] with x hx
    have hts_nn : 0 ≤ ∑' k : ℕ, x ^ (a * b ^ k) :=
      tsum_nonneg (fun k => (Real.rpow_pos_of_pos hx.1 _).le)
    dsimp [F]
    rw [abs_mul, abs_of_nonneg hts_nn]
    exact hW_tsum_le x hx
  refine ⟨hF_int, ?_⟩
  have hDCT : Filter.Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..1, FN N x)
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1, F x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence dom
      (Filter.Eventually.of_forall hFN_meas) ?_ hdom_int ?_
    · refine Filter.Eventually.of_forall (fun N => ?_)
      filter_upwards [ae_uIoc_mem_Ioo] with x hx_imp hmem
      exact hFN_bound N x (hx_imp hmem)
    · filter_upwards [ae_uIoc_mem_Ioo] with x hx_imp hmem
      exact hFN_tendsto_pt x (hx_imp hmem)
  -- Evaluate the limit of (N : ℝ) * log b + gaussI (a / b + c) - gaussI (c + a / b * b ^ N)
  have hαN_atTop : Filter.Tendsto (fun N : ℕ => c + a / b * b ^ N)
      Filter.atTop Filter.atTop := by
    have hbN : Filter.Tendsto (fun N : ℕ => b ^ N) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hb
    have hab_div : 0 < a / b := div_pos ha hb_pos
    exact Filter.tendsto_atTop_add_const_left Filter.atTop c
      (Filter.Tendsto.const_mul_atTop hab_div hbN)
  have hI_sub_logN : Filter.Tendsto
      (fun N : ℕ => gaussI (c + a / b * b ^ N) - Real.log (c + a / b * b ^ N))
      Filter.atTop (nhds Real.eulerMascheroniConstant) :=
    gaussI_sub_log_tendsto.comp hαN_atTop
  have hlog_diff : Filter.Tendsto
      (fun N : ℕ => Real.log (c + a / b * b ^ N) - (N : ℝ) * Real.log b)
      Filter.atTop (nhds (Real.log (a / b))) := by
    have hbN_inv : Filter.Tendsto (fun N : ℕ => c * (b⁻¹) ^ N) Filter.atTop (nhds 0) := by
      have hinv_lt1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
      have hinv_nn : 0 ≤ b⁻¹ := inv_nonneg.mpr hb_pos.le
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt1).const_mul c
    have harg : Filter.Tendsto (fun N : ℕ => c * (b⁻¹) ^ N + a / b)
        Filter.atTop (nhds (a / b)) := by
      simpa using hbN_inv.add tendsto_const_nhds
    have hlog_arg : Filter.Tendsto (fun N : ℕ => Real.log (c * (b⁻¹) ^ N + a / b))
        Filter.atTop (nhds (Real.log (a / b))) :=
      (Real.continuousAt_log (div_pos ha hb_pos).ne').tendsto.comp harg
    refine hlog_arg.congr (fun N => ?_)
    have hbN_pos : 0 < b ^ N := pow_pos hb_pos N
    have hnum_pos : 0 < c + a / b * b ^ N := by
      have : 0 < a / b * b ^ N := mul_pos (div_pos ha hb_pos) hbN_pos
      linarith
    have hrew : c * (b⁻¹) ^ N + a / b = (c + a / b * b ^ N) / b ^ N := by
      rw [inv_pow]
      field_simp [hbN_pos.ne']
    rw [hrew, Real.log_div hnum_pos.ne' hbN_pos.ne', Real.log_pow]
  have hRHS_lim : Filter.Tendsto
      (fun N : ℕ => (N : ℝ) * Real.log b + gaussI (a / b + c) - gaussI (c + a / b * b ^ N))
      Filter.atTop (nhds (logDeriv Real.Gamma (a / b + c) - Real.log (a / b))) := by
    have hcomb := (tendsto_const_nhds (x := gaussI (a / b + c))).sub
      (hI_sub_logN.add hlog_diff)
    have hval : gaussI (a / b + c) -
        (Real.eulerMascheroniConstant + Real.log (a / b)) =
        logDeriv Real.Gamma (a / b + c) - Real.log (a / b) := by
      have hg := gaussI_eq_logDeriv_Gamma_add_gamma (by positivity : 0 < a / b + c)
      linarith
    rw [hval] at hcomb
    refine hcomb.congr (fun N => by ring)
  have hRHS_int : Filter.Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..1, FN N x)
      Filter.atTop (nhds (logDeriv Real.Gamma (a / b + c) - Real.log (a / b))) :=
    hRHS_lim.congr (fun N => (integral_partial_sum ha hb hc N).symm)
  exact tendsto_nhds_unique hDCT hRHS_int
