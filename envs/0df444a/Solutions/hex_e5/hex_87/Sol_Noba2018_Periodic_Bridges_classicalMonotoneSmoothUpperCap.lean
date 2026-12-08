-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalMonotoneSmoothUpperCap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:47:52.035183+00:00
-- url     : https://prove2.me/submissions/d9a4e809-ae0b-42f8-a22c-01b04bfe2d65

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
open scoped Interval
noncomputable section
set_option autoImplicit false


/-- A monotone C² upper cap, equal to identity on the whole left of B
and constant from B+1 on. In particular its slope vanishes smoothly at the
capping level, so the exact capped transition expansion applies. -/
theorem solution (B : ℝ) :
    ∃ c : ℝ → ℝ, ContDiff ℝ 2 c ∧ Monotone c ∧ (∀ t ≤ B, c t = t) ∧
      (∀ t ≥ B+1, c t = c (B+1)) ∧ ∀ t, c t = c (min t (B+1)) := by
  let F := fun t : ℝ => ∫ s in (0 : ℝ)..t, Real.smoothTransition s
  let c := fun t : ℝ => t - F (t-B)
  have hD (t : ℝ) : HasDerivAt F (Real.smoothTransition t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (Real.smoothTransition.continuous.intervalIntegrable _ _)
      Real.smoothTransition.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      Real.smoothTransition.continuousAt
  have hcD (t : ℝ) : HasDerivAt c (1-Real.smoothTransition (t-B)) t := by
    have H := (hD (t-B)).comp t ((hasDerivAt_id t).sub_const B)
    have H' : HasDerivAt (fun z : ℝ => F (z-B)) (Real.smoothTransition (t-B)) t := by
      simpa only [Function.comp_def,id_eq,mul_one] using H
    exact (show HasDerivAt (fun z : ℝ => z) 1 t from hasDerivAt_id t).sub H'
  have hDiff : Differentiable ℝ c := fun t => (hcD t).differentiableAt
  have hDeq : deriv c = fun t => 1-Real.smoothTransition (t-B) :=
    funext fun t => (hcD t).deriv
  have hC : ContDiff ℝ 2 c := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv,hDeq]
    exact ⟨hDiff,by simp, by fun_prop⟩
  have hM : Monotone c := monotone_of_deriv_nonneg hDiff
    (fun t => by rw [hDeq]; exact sub_nonneg.mpr (Real.smoothTransition.le_one _))
  have hleft (t : ℝ) (ht : t ≤ B) : c t = t := by
    change t - (∫ s in (0 : ℝ)..(t-B), Real.smoothTransition s) = t
    have hF : (∫ s in (0 : ℝ)..(t-B), Real.smoothTransition s) = 0 := by
      calc
        _ = ∫ s in (0 : ℝ)..(t-B), (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_ge (sub_nonpos.mpr ht)]
          intro y hy
          exact Real.smoothTransition.zero_of_nonpos hy.2
        _ = _ := intervalIntegral.integral_zero
    rw [hF,sub_zero]
  have hright (t : ℝ) (ht : B+1 ≤ t) : c t = c (B+1) := by
    have hF' : (∫ s in (1 : ℝ)..(t-B), Real.smoothTransition s) = t-B-1 := by
      have hh : (1 : ℝ) ≤ t-B := by linarith
      calc
        _ = ∫ s in (1 : ℝ)..(t-B), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hh]
          intro y hy
          exact Real.smoothTransition.one_of_one_le hy.1
        _ = _ := by simp
    have hFF := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (Real.smoothTransition.continuous.intervalIntegrable (0 : ℝ) 1)
      (Real.smoothTransition.continuous.intervalIntegrable (1 : ℝ) (t-B))
    rw [hF'] at hFF
    have hB : B+1-B = 1 := by ring
    simp only [c,F,hB]
    linarith
  refine ⟨c,hC,hM,hleft,hright,?_⟩
  intro t
  by_cases ht : t ≤ B+1
  · rw [min_eq_left ht]
  · rw [min_eq_right (not_le.mp ht).le]
    exact hright t (not_le.mp ht).le


#print axioms solution
