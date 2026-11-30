-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.tiltedJumpTailVanishes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:00:00.268115+00:00
-- url     : https://prove2.me/submissions/84b97562-c029-42c8-b184-f22ba82154fa

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- The tilted jump-tail correction tends to zero. -/
theorem solution
    (Pi : Measure ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hi : IntegrableOn (fun z : ℝ => Real.exp (a*z)-1) (Ioi 0) Pi) :
    Tendsto (fun u : ℝ =>
      ∫ z in Ioi u, Real.exp (a*z)-Real.exp (a*u) ∂Pi) atTop (nhds 0) := by
  let μ := Pi.restrict (Ioi 0)
  let F : ℝ → ℝ → ℝ := fun u =>
    (Ioi u).indicator (fun z => Real.exp (a*z)-Real.exp (a*u))
  have hm : ∀ u, Measurable (F u) := by
    intro u
    exact Measurable.indicator (by fun_prop) measurableSet_Ioi
  have hb : ∀ᶠ u : ℝ in atTop, ∀ᵐ z ∂μ, ‖F u z‖ ≤ Real.exp (a*z)-1 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioi (a := (0 : ℝ)))]
      with z hz
    have hz' : 0 < z := hz
    have hzexp : 1 ≤ Real.exp (a*z) :=
      Real.one_le_exp_iff.mpr (mul_nonneg ha hz'.le)
    by_cases hzu : u < z
    · have hle : Real.exp (a*u) ≤ Real.exp (a*z) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzu.le ha)
      have huexp : 1 ≤ Real.exp (a*u) :=
        Real.one_le_exp_iff.mpr (mul_nonneg ha hu)
      simp only [F, indicator_of_mem (show z ∈ Ioi u from hzu),
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
    · rw [show F u z = 0 from indicator_of_notMem (show z ∉ Ioi u from hzu) _,
        norm_zero]
      exact sub_nonneg.mpr hzexp
  have hl : ∀ᵐ z ∂μ, Tendsto (fun u => F u z) atTop (nhds 0) := by
    apply Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop z] with u hu
    simp [F, not_lt.mpr hu]
  have hD := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (fun z => Real.exp (a*z)-1)
    (Eventually.of_forall fun u => (hm u).aestronglyMeasurable) hb hi hl
  simp only [integral_zero] at hD
  apply hD.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  dsimp [F, μ]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  rw [inter_eq_left.mpr (Ioi_subset_Ioi hu)]
