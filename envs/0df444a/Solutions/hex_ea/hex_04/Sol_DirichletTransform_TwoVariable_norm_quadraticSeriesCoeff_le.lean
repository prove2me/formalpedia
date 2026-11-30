-- Prove2me | solution 1 for DirichletTransform.TwoVariable.norm_quadraticSeriesCoeff_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:53.964059+00:00
-- url     : https://prove2.me/submissions/31eba045-ea96-4fd9-a914-c10fdd8f68f6

module
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Bounds
public import Definitions.hex_92.hex_48.Def_Carlson_TwoVariable_QuadraticSeries
public import Theorems.hex_d5.hex_b7.Thm_ascPochhammer_eval_double

section
open Complex
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
private lemma pochhammer_ne_zero {c : ℂ} (hc : 0 < c.re) (n : ℕ) :
    (ascPochhammer ℂ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hk⟩
  have h := congrArg Complex.re hk
  simp only [natCast_re, neg_re] at h
  linarith
private lemma norm_pochhammer_le_factorial_mul_pow (a : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (n.factorial : ℝ) * (‖a‖ + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, norm_mul]
    have h : ‖a + (n : ℂ)‖ ≤ (n + 1) * (‖a‖ + 1) := by
      have h₀ := norm_add_le a (n : ℂ)
      simp only [norm_natCast] at h₀
      nlinarith [norm_nonneg a, Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ ((n.factorial : ℝ) * (‖a‖ + 1) ^ n) * ((n + 1) * (‖a‖ + 1)) :=
        mul_le_mul ih h (norm_nonneg _) (by positivity)
      _ = _ := by rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]; ring
private lemma norm_half_pochhammer_le {c : ℂ} (hc : 1 / 2 ≤ c.re) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval (1 / 2)‖ ≤ ‖(ascPochhammer ℂ n).eval c‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_eval, norm_mul]
    apply mul_le_mul ih _ (norm_nonneg _) (norm_nonneg _)
    calc
      ‖(1 / 2 : ℂ) + n‖ = 1 / 2 + (n : ℝ) := by
        rw [show (1 / 2 : ℂ) + n = ((1 / 2 + (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (c + n).re := by simp only [add_re, natCast_re]; linarith
      _ ≤ ‖c + n‖ := re_le_norm _
private lemma quadraticSeriesCoeff_eq_binomial (a c : ℂ) (hc : 0 < c.re) (m k : ℕ) :
    quadraticSeriesCoeff a c m k =
      ((ascPochhammer ℂ (2 * m + k)).eval a / ((2 * m + k).factorial : ℂ)) *
        ((2 * m + k).choose k : ℂ) * 4 ^ m *
        ((ascPochhammer ℂ m).eval (1 / 2) / (ascPochhammer ℂ m).eval c) * (-1) ^ k := by
  have hfac : ((2 * m + k).choose k : ℂ) * ((2 * m).factorial : ℂ) * k.factorial =
      (2 * m + k).factorial := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (2 * m) k
  have hdouble : ((2 * m).factorial : ℂ) =
      4 ^ m * (ascPochhammer ℂ m).eval (1 / 2) * (m.factorial : ℂ) := by
    have H := ascPochhammer_eval_double (1 / 2 : ℂ) m
    norm_num [ascPochhammer_eval_one] at H ⊢
    exact H
  have hfactorial (l : ℕ) : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  dsimp [quadraticSeriesCoeff]
  field_simp [pochhammer_ne_zero hc m, hfactorial]
  rw [hdouble] at hfac
  linear_combination -(ascPochhammer ℂ (2 * m + k)).eval a * hfac
end DirichletTransform.TwoVariable
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (a c : ℂ) (hc : 1 / 2 ≤ c.re) (m k : ℕ) :
    ‖quadraticSeriesCoeff a c m k‖ ≤ (4 * (‖a‖ + 1)) ^ (2 * m + k) := by
  have hcpos : 0 < c.re := by linarith
  have ha : ‖(ascPochhammer ℂ (2 * m + k)).eval a / ((2 * m + k).factorial : ℂ)‖ ≤
      (‖a‖ + 1) ^ (2 * m + k) := by
    rw [norm_div, norm_natCast, div_le_iff₀ (by positivity)]
    simpa [mul_comm] using norm_pochhammer_le_factorial_mul_pow a (2 * m + k)
  have hb : ‖(ascPochhammer ℂ m).eval (1 / 2) / (ascPochhammer ℂ m).eval c‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr (pochhammer_ne_zero hcpos m))]
    exact norm_half_pochhammer_le hc m
  have hchoose : (((2 * m + k).choose k : ℕ) : ℝ) ≤ 2 ^ (2 * m + k) := by
    exact_mod_cast Nat.choose_le_two_pow (2 * m + k) k
  have hfour : (4 : ℝ) ^ m ≤ 2 ^ (2 * m + k) := by
    calc
      _ = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [quadraticSeriesCoeff_eq_binomial a c hcpos]
  simp only [norm_mul, norm_pow, norm_natCast, norm_ofNat, norm_neg, norm_one, one_pow, mul_one]
  calc
    _ ≤ (‖a‖ + 1) ^ (2 * m + k) * 2 ^ (2 * m + k) * 2 ^ (2 * m + k) * 1 := by
      gcongr
    _ = _ := by simp only [mul_one, ← mul_pow]; congr 1; ring
end DirichletTransform.TwoVariable
