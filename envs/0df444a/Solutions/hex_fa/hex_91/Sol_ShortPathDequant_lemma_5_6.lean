-- Prove2me | solution 1 for ShortPathDequant.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:11:28.145221+00:00
-- url     : https://prove2.me/submissions/5d1b4a9a-5251-491e-b5ae-bf288fd7e051

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Theorems.hex_d2.hex_0e.Thm_ShortPathDequant_lemma_5_5

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant

private lemma two_rpow_h (x : ℝ) (N : ℕ) :
    (2 : ℝ) ^ ((N : ℝ) * h x) = Real.exp ((N : ℝ) * Real.binEntropy x) := by
  rw [Real.rpow_def_of_pos (by norm_num), h]
  congr 1
  have : Real.log 2 ≠ 0 := by positivity
  field_simp

/-- The key estimate `N (H(t) - H(⌊Nt⌋/N)) ≤ 1 + log N` (natural logarithms). -/
private lemma key (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (N : ℝ) * Real.binEntropy t ≤
      1 + Real.log N + (N : ℝ) * Real.binEntropy ((⌊(N : ℝ) * t⌋₊ : ℝ) / N) := by
  set r := ⌊(N : ℝ) * t⌋₊ with hr
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNt0 : 0 ≤ (N : ℝ) * t := by positivity
  have hr1 : (r : ℝ) ≤ N * t := Nat.floor_le hNt0
  have hr2 : (N : ℝ) * t < r + 1 := Nat.lt_floor_add_one _
  set p : ℝ := (r : ℝ) / N with hp
  have hpt : p ≤ t := by rw [hp, div_le_iff₀ hNpos]; linarith
  have htp : t - p < 1 / N := by
    rw [hp]
    have : t - (r : ℝ) / N = ((N : ℝ) * t - r) / N := by field_simp
    rw [this, div_lt_div_iff_of_pos_right hNpos]
    linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · -- r = 0
    have hp0 : p = 0 := by rw [hp, hr0]; simp
    rw [hp0, Real.binEntropy_zero, mul_zero, add_zero]
    rcases Nat.lt_or_ge N 2 with hN2 | hN2
    · have hN1 : N = 1 := by omega
      subst hN1
      simp only [Nat.cast_one, one_mul, Real.log_one, add_zero]
      have h1 := Real.binEntropy_le_log_two (p := t)
      have h2 := Real.log_two_lt_d9
      linarith
    · have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have htN : t ≤ 1 / N := by
        have : t < 1 / N := by rw [hp0] at htp; linarith
        exact this.le
      have hmono : Real.binEntropy t ≤ Real.binEntropy (1 / N) := by
        apply Real.binEntropy_strictMonoOn.monotoneOn
        · exact ⟨ht0, by norm_num; linarith⟩
        · refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hNpos]; norm_num; linarith
        · exact htN
      have hval : (N : ℝ) * Real.binEntropy (1 / N) =
          Real.log N + ((N : ℝ) - 1) * Real.log ((N : ℝ) / (N - 1)) := by
        unfold Real.binEntropy
        have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
        have e1 : (1 / (N : ℝ))⁻¹ = N := by field_simp
        have e2 : (1 - 1 / (N : ℝ))⁻¹ = N / (N - 1) := by field_simp
        rw [e1, e2]
        field_simp
      have hlog : Real.log ((N : ℝ) / (N - 1)) ≤ (N : ℝ) / (N - 1) - 1 :=
        Real.log_le_sub_one_of_pos (by apply div_pos hNpos; linarith)
      have hfrac : ((N : ℝ) - 1) * ((N : ℝ) / (N - 1) - 1) = 1 := by
        have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      have hN1' : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
      calc (N : ℝ) * Real.binEntropy t ≤ (N : ℝ) * Real.binEntropy (1 / N) :=
            mul_le_mul_of_nonneg_left hmono hNpos.le
        _ = Real.log N + ((N : ℝ) - 1) * Real.log ((N : ℝ) / (N - 1)) := hval
        _ ≤ Real.log N + ((N : ℝ) - 1) * ((N : ℝ) / (N - 1) - 1) := by
            gcongr
        _ = 1 + Real.log N := by rw [hfrac]; ring
  · -- r ≥ 1
    have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr0
    have hp0 : 0 < p := by rw [hp]; positivity
    have hlogp : -Real.log p ≤ Real.log N := by
      rw [hp, Real.log_div (by positivity) hNpos.ne']
      have : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr1'
      linarith
    have hlogp0 : 0 ≤ -Real.log p := by
      have : p ≤ 1 := by linarith
      have := Real.log_nonpos hp0.le this
      linarith
    have hdiff : Real.binEntropy t - Real.binEntropy p ≤ (-Real.log p) * (t - p) := by
      rcases eq_or_lt_of_le hpt with heq | hlt
      · rw [heq]; simp
      · obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_slope Real.binEntropy hlt
          Real.binEntropy_continuous.continuousOn
          (fun x hx => (Real.differentiableAt_binEntropy (by linarith [hx.1])
            (by linarith [hx.2])).differentiableWithinAt)
        rw [Real.deriv_binEntropy] at hderiv
        have hξ0 : 0 < ξ := lt_trans hp0 hξ.1
        have hξ1 : ξ < 1 := by linarith [hξ.2]
        have hle : Real.log (1 - ξ) - Real.log ξ ≤ -Real.log p := by
          have h1 : Real.log (1 - ξ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
          have h2 : Real.log p ≤ Real.log ξ := Real.log_le_log hp0 hξ.1.le
          linarith
        have htp' : 0 < t - p := by linarith
        rw [hderiv] at hle
        rw [div_le_iff₀ htp'] at hle
        linarith
    have hNtp : (N : ℝ) * (t - p) ≤ 1 := by
      have := htp
      rw [lt_div_iff₀ hNpos] at this
      linarith
    calc (N : ℝ) * Real.binEntropy t
        = (N : ℝ) * (Real.binEntropy t - Real.binEntropy p) + (N : ℝ) * Real.binEntropy p := by ring
      _ ≤ (N : ℝ) * ((-Real.log p) * (t - p)) + (N : ℝ) * Real.binEntropy p := by
          gcongr
      _ = (-Real.log p) * ((N : ℝ) * (t - p)) + (N : ℝ) * Real.binEntropy p := by ring
      _ ≤ (-Real.log p) * 1 + (N : ℝ) * Real.binEntropy p := by
          gcongr
      _ ≤ 1 + Real.log N + (N : ℝ) * Real.binEntropy p := by linarith

/-- **Lemma 5.6** (Rounded binomial lower bound), arXiv:2604.12131v1, p. 26 (PDF 28):
for an integer `N ≥ 1`, `t ∈ [0, 1/2]` and `r = ⌊N t⌋`, `C(N, r) ≥ 2^{N h(t)} / (e N (N + 1))`. -/
theorem solution (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (2 : ℝ) ^ (N * h t) / (Real.exp 1 * N * (N + 1)) ≤ (N.choose ⌊N * t⌋₊ : ℝ) := by
  set r := ⌊(N : ℝ) * t⌋₊ with hr
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hrN : r ≤ N := by
    apply Nat.floor_le_of_le
    nlinarith
  have h55 := ShortPathDequant.lemma_5_5 N r hN hrN
  rw [two_rpow_h] at h55 ⊢
  have hk := key N hN t ht0 ht1
  rw [← hr] at hk
  refine le_trans ?_ h55
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hexp : Real.exp ((N : ℝ) * Real.binEntropy t) ≤
      Real.exp 1 * N * Real.exp ((N : ℝ) * Real.binEntropy ((r : ℝ) / N)) := by
    calc Real.exp ((N : ℝ) * Real.binEntropy t)
        ≤ Real.exp (1 + Real.log N + (N : ℝ) * Real.binEntropy ((r : ℝ) / N)) :=
          Real.exp_le_exp.mpr hk
      _ = Real.exp 1 * N * Real.exp ((N : ℝ) * Real.binEntropy ((r : ℝ) / N)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hNpos]
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  calc Real.exp ((N : ℝ) * Real.binEntropy t) * ((N : ℝ) + 1)
      ≤ (Real.exp 1 * N * Real.exp ((N : ℝ) * Real.binEntropy ((r : ℝ) / N))) * ((N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hexp hN1.le
    _ = Real.exp ((N : ℝ) * Real.binEntropy ((r : ℝ) / N)) * (Real.exp 1 * N * (N + 1)) := by ring
