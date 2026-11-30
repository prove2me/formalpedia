-- Prove2me | solution 1 for LefebvreVariations.hoeffding_strict_single_variable
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-29T00:58:13.388197+00:00
-- url     : https://prove2.me/submissions/fb4945a6-70ba-484a-b207-acd178e3b309

import Mathlib

open MeasureTheory ProbabilityTheory

namespace HoeffW

lemma exp_lt_of (p q : ℕ) (c : ℝ) (hq : 0 < q) (hp : 0 < p) (hc : 0 ≤ c)
    (h : (2.7182818286 : ℝ) ^ p < c ^ q) : Real.exp ((p : ℝ) / q) < c := by
  have e1 : Real.exp ((p : ℝ) / q) ^ q = Real.exp 1 ^ p := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    field_simp
  have e2 : Real.exp 1 ^ p < (2.7182818286 : ℝ) ^ p :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by omega)
  have : Real.exp ((p : ℝ) / q) ^ q < c ^ q := by rw [e1]; exact e2.trans h
  exact lt_of_pow_lt_pow_left₀ q hc this

lemma key (y : ℝ) (h1 : 0.6931 ≤ y) (h2 : y ≤ 2) : Real.exp y < 4 * y := by
  have b1 : Real.exp ((1 : ℕ) / (1 : ℕ) : ℝ) < 2.7724 := exp_lt_of 1 1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 : Real.exp ((13 : ℕ) / (10 : ℕ) : ℝ) < 4 := exp_lt_of 13 10 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Real.exp ((16 : ℕ) / (10 : ℕ) : ℝ) < 5.2 := exp_lt_of 16 10 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : Real.exp ((18 : ℕ) / (10 : ℕ) : ℝ) < 6.4 := exp_lt_of 18 10 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 : Real.exp ((39 : ℕ) / (20 : ℕ) : ℝ) < 7.2 := exp_lt_of 39 20 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 : Real.exp ((2 : ℕ) / (1 : ℕ) : ℝ) < 7.8 := exp_lt_of 2 1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at b1 b2 b3 b4 b5 b6
  rcases le_or_gt y 1 with h | h
  · have := Real.exp_le_exp.mpr h; linarith
  rcases le_or_gt y (13/10 : ℝ) with h' | h'
  · have := Real.exp_le_exp.mpr h'; linarith
  rcases le_or_gt y (8/5 : ℝ) with h'' | h''
  · have := Real.exp_le_exp.mpr h''; linarith
  rcases le_or_gt y (9/5 : ℝ) with h3 | h3
  · have := Real.exp_le_exp.mpr h3; linarith
  rcases le_or_gt y (39/20 : ℝ) with h4 | h4
  · have := Real.exp_le_exp.mpr h4; linarith
  · have := Real.exp_le_exp.mpr h2; linarith

end HoeffW

open HoeffW in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 1 ≤ n) (hn1 : n = 1) (X : Fin n → Ω → ℝ) (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X P) (b : ℝ) (hb : 0 < b) (hX : ∀ k ω, 0 ≤ X k ω ∧ X k ω ≤ b)
    (t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | t < |(∑ k, X k ω) / n - ∫ ω', (∑ k, X k ω') / n ∂P|} <
      2 * Real.exp (-2 * n * t ^ 2 / b ^ 2) := by
  subst hn1
  simp only [Fin.sum_univ_one, Nat.cast_one, div_one, mul_one]
  set Y := X 0 with hYdef
  have hYm : Measurable Y := hX_meas 0
  have hY : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ b := hX 0
  set m := ∫ ω, Y ω ∂P with hm
  have hm0 : 0 ≤ m := integral_nonneg (fun ω => (hY ω).1)
  have hmb : m ≤ b := by
    have : ∫ ω, Y ω ∂P ≤ ∫ ω, b ∂P :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => (hY ω).1)
        (integrable_const b) (Filter.Eventually.of_forall fun ω => (hY ω).2)
    simpa using this
  set y := 2 * t ^ 2 / b ^ 2 with hy
  have hexp : -2 * t ^ 2 / b ^ 2 = -y := by rw [hy]; ring
  rw [hexp]
  have hb2 : 0 < b ^ 2 := by positivity
  rcases le_or_gt 2 y with hy2 | hy2
  · -- t ≥ b: the event is empty
    have htb : b ≤ t := by
      have : b ^ 2 ≤ t ^ 2 := by
        rw [hy, le_div_iff₀ hb2] at hy2; nlinarith
      nlinarith
    have hE : {ω | t < |Y ω - m|} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have := hY ω
      rw [abs_le]; constructor <;> linarith
    rw [hE, measureReal_empty]
    positivity
  rcases lt_or_ge y 0.6931 with hyl | hyl
  · -- small deviation: probability ≤ 1 < 2 exp(-y)
    have h1 : P.real {ω | t < |Y ω - m|} ≤ 1 := measureReal_le_one
    have hl2 := Real.log_two_gt_d9
    have : Real.exp (-Real.log 2) < Real.exp (-y) := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at this
    linarith
  · -- Chebyshev + Popoviciu
    have ht0 : 0 < t := by
      by_contra h0
      have : t = 0 := le_antisymm (not_lt.mp h0) ht
      rw [hy, this] at hyl; norm_num at hyl
    have hmem : MemLp Y 2 P := by
      refine MemLp.of_bound hYm.aestronglyMeasurable b (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hY ω]
    have hcheb := meas_ge_le_variance_div_sq hmem ht0
    have hvar : variance Y P ≤ ((b - 0) / 2) ^ 2 :=
      variance_le_sq_of_bounded (Filter.Eventually.of_forall fun ω => ⟨(hY ω).1, (hY ω).2⟩)
        hYm.aemeasurable
    have hsub : {ω | t < |Y ω - m|} ⊆ {ω | t ≤ |Y ω - ∫ ω, Y ω ∂P|} := by
      intro ω hω; simp only [Set.mem_setOf_eq] at hω ⊢; exact hω.le
    have hP1 : P.real {ω | t < |Y ω - m|} ≤ P.real {ω | t ≤ |Y ω - ∫ ω, Y ω ∂P|} :=
      measureReal_mono hsub
    have hP2 : P.real {ω | t ≤ |Y ω - ∫ ω, Y ω ∂P|} ≤ variance Y P / t ^ 2 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
    have hP3 : variance Y P / t ^ 2 ≤ b ^ 2 / (4 * t ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : variance Y P ≤ b ^ 2 / 4 := by linarith [show ((b - 0) / 2) ^ 2 = b ^ 2 / 4 by ring]
      nlinarith [sq_nonneg t]
    have hk := key y hyl hy2.le
    have hy0 : 0 < y := by linarith
    have hfin : b ^ 2 / (4 * t ^ 2) < 2 * Real.exp (-y) := by
      have e : b ^ 2 / (4 * t ^ 2) = 1 / (2 * y) := by
        rw [hy]; field_simp; ring
      rw [e, Real.exp_neg, div_lt_iff₀ (by positivity)]
      have hE := Real.exp_pos y
      field_simp
      nlinarith
    linarith
