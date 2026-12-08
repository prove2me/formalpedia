-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.scalePrimitiveJumpSign
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:40:11.770301+00:00
-- url     : https://prove2.me/submissions/5572ba7b-cafc-4bc9-8079-fe033159b10f

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem solution (A : ℝ → ℝ) (hA : Monotone A) (hn : ∀ x, 0 ≤ A x)
    (hD : ∀ x > 0, deriv (Wbar A) x = A x) :
    Monotone (Wbar A) ∧
    ∀ x > 0, ∀ z < 0,
      (if -1 < z then 0 ≤ SpectrallyNegativeLevy.generatorIntegrand (Wbar A) x z
                 else SpectrallyNegativeLevy.generatorIntegrand (Wbar A) x z ≤ 0) := by
  have hI (a b : ℝ) : IntervalIntegrable A volume a b := hA.intervalIntegrable
  have hDelta (u v : ℝ) :
      Wbar A v-Wbar A u = ∫ s in u..v, A s := by
    have H := intervalIntegral.integral_add_adjacent_intervals (hI 0 u) (hI u v)
    dsimp [Wbar]
    linarith
  have hM : Monotone (Wbar A) := by
    intro u v huv
    exact sub_nonneg.mp (by
      rw [hDelta]
      exact intervalIntegral.integral_nonneg huv (fun x _ => hn x))
  refine ⟨hM,?_⟩
  intro x hx z hz
  have hzx : x+z ≤ x := by linarith
  by_cases hf : -1 < z
  · rw [if_pos hf]
    have H : (∫ s in x+z..x, A s) ≤ ∫ _ in x+z..x, A x :=
      intervalIntegral.integral_mono_on hzx (hI _ _) (intervalIntegrable_const)
        (fun s hs => hA hs.2)
    rw [intervalIntegral.integral_const,smul_eq_mul,← hDelta] at H
    unfold SpectrallyNegativeLevy.generatorIntegrand
    have hzmem : z ∈ Ioo (-1 : ℝ) 1 := ⟨hf,hz.trans zero_lt_one⟩
    rw [hD x hx,indicator_of_mem hzmem]
    simp only [Pi.one_apply,mul_one]
    linarith
  · rw [if_neg hf]
    unfold SpectrallyNegativeLevy.generatorIntegrand
    have hzmem : z ∉ Ioo (-1 : ℝ) 1 := fun h => hf h.1
    rw [indicator_of_notMem hzmem]
    simp only [mul_zero,sub_zero]
    exact sub_nonpos.mpr (hM hzx)
