-- Prove2me | solution 1 for FiniteEnergyPlane.norm_fourierCoeffOn_mul_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T14:55:14.95087+00:00
-- url     : https://prove2.me/submissions/ac0a4b49-8d28-41d0-a3cd-62da274d2e97

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Basic



/-! Fourier coefficients of a smooth `1`-periodic function decay rapidly. -/
namespace FiniteEnergyPlane

open MeasureTheory Set
open scoped ContDiff Real

lemma periodic_iteratedDeriv_aux {γ : ℝ → ℂ} (hper : Function.Periodic γ 1) (j : ℕ) :
    Function.Periodic (iteratedDeriv j γ) 1 := by
  induction j with
  | zero => simpa using hper
  | succ j ih =>
    intro x
    rw [iteratedDeriv_succ]
    have : (fun y => iteratedDeriv j γ (y + 1)) = iteratedDeriv j γ := funext ih
    rw [← deriv_comp_add_const, this]

lemma fourierCoeffOn_le_aux {g : ℝ → ℂ} {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖g x‖ ≤ M) (n : ℤ) :
    ‖fourierCoeffOn zero_lt_one g n‖ ≤ M := by
  rw [fourierCoeffOn_eq_integral, norm_smul]
  have e : ‖(1 / (1 - 0 : ℝ))‖ = 1 := by norm_num
  rw [e, one_mul]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M)
    (f := fun x : ℝ => fourier (-n) (x : AddCircle (1 - 0 : ℝ)) • g x) ?_
  · simpa using this
  · intro x hx
    rw [norm_smul]
    have h1 : ‖(fourier (-n) (x : AddCircle (1 - 0 : ℝ)) : ℂ)‖ = 1 := by
      simp [fourier_coe_apply, Complex.norm_exp]
    rw [h1, one_mul]
    apply hM
    rw [uIoc_of_le zero_le_one] at hx
    exact ⟨le_of_lt hx.1, hx.2⟩

lemma fourierCoeffOn_iteratedDeriv_aux {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ 1) {n : ℤ} (hn : n ≠ 0) (m : ℕ) :
    fourierCoeffOn zero_lt_one γ n =
      fourierCoeffOn zero_lt_one (iteratedDeriv m γ) n / (2 * π * Complex.I * n) ^ m := by
  have hne : (2 * π * Complex.I * n : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hn]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih]
    have hd : ∀ x, x ∈ uIcc (0 : ℝ) 1 →
        HasDerivAt (iteratedDeriv m γ) (iteratedDeriv (m + 1) γ x) x := by
      intro x _
      rw [iteratedDeriv_succ]
      exact ((hγ.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top _)) x).hasDerivAt
    have hi : IntervalIntegrable (iteratedDeriv (m + 1) γ) volume 0 1 :=
      (hγ.continuous_iteratedDeriv (m + 1) (by exact_mod_cast le_top)).intervalIntegrable _ _
    have h := fourierCoeffOn_of_hasDerivAt zero_lt_one hn hd hi
    have hp : iteratedDeriv m γ 1 = iteratedDeriv m γ 0 := by
      simpa using periodic_iteratedDeriv_aux hper m 0
    rw [h, hp]
    simp only [sub_self, mul_zero, zero_sub]
    push_cast
    field_simp
    ring

theorem norm_fourierCoeffOn_mul_pow_le_aux (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ 1) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℤ, ‖fourierCoeffOn zero_lt_one γ n‖ * |(n : ℝ)| ^ m ≤ C := by
  have hb : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv j γ x‖ ≤ M := by
    intro j
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hγ.continuous_iteratedDeriv j (by exact_mod_cast le_top)).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx => le_trans (hM x hx) (le_max_left _ _)⟩
  obtain ⟨Mm, hMm0, hMm⟩ := hb m
  obtain ⟨M0, hM00, hM0⟩ := hb 0
  refine ⟨Mm + M0, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, mul_one]
      have := fourierCoeffOn_le_aux (g := γ) (M := M0) (by simpa using hM0) 0
      linarith
    · simp [zero_pow (Nat.pos_iff_ne_zero.mp hm)]; positivity
  · rw [fourierCoeffOn_iteratedDeriv_aux hγ hper hn m, norm_div, norm_pow]
    have hc := fourierCoeffOn_le_aux (hMm) n
    have hnorm : ‖(2 * π * Complex.I * n : ℂ)‖ = 2 * π * |(n : ℝ)| := by
      simp [Complex.norm_mul, Complex.norm_intCast, abs_of_pos Real.pi_pos]
    rw [hnorm]
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    have hpos : 0 < (2 * π * |(n : ℝ)|) ^ m := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    have h2 : |(n : ℝ)| ^ m ≤ (2 * π * |(n : ℝ)|) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [Real.two_le_pi]
    calc ‖fourierCoeffOn zero_lt_one (iteratedDeriv m γ) n‖ * |(n : ℝ)| ^ m
        ≤ Mm * (2 * π * |(n : ℝ)|) ^ m := by
          apply mul_le_mul hc h2 (by positivity) hMm0
      _ ≤ (Mm + M0) * (2 * π * |(n : ℝ)|) ^ m := by
          apply mul_le_mul_of_nonneg_right (by linarith) hpos.le

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ 1) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℤ, ‖fourierCoeffOn zero_lt_one γ n‖ * |(n : ℝ)| ^ m ≤ C :=
  norm_fourierCoeffOn_mul_pow_le_aux γ hγ hper m
