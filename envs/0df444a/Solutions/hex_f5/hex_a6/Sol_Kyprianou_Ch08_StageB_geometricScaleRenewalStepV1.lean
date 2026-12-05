-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.geometricScaleRenewalStepV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:56:32.596249+00:00
-- url     : https://prove2.me/submissions/98a13a71-2466-4216-86b6-292559da6dd4

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν G : Measure ℝ) [SFinite ν] [SFinite G]
    (M : ℕ → Measure ℝ) [∀ n, SFinite (M n)]
    (h0 : M 0 = Measure.dirac (0 : ℝ))
    (hrec : ∀ n, M (n+1) = ν.conv (M n))
    (hG : G = Measure.sum M)
    (hν : ν (Iic (0 : ℝ)) = 0) (hGs : G (Iio (0 : ℝ)) = 0) (c : ℝ≥0∞) :
    (c • G).restrict (Ioi (0 : ℝ)) = ν.conv (c • G) ∧
    c • G = c • Measure.dirac (0 : ℝ) + (c • G).restrict (Ioi (0 : ℝ)) := by
  have hshift : ν.conv G = Measure.sum (fun n => M (n+1)) := by
    rw [hG, Measure.conv, Measure.prod_sum_right,
      Measure.map_sum (by fun_prop : Measurable (fun p : ℝ×ℝ => p.1+p.2)).aemeasurable]
    apply congrArg Measure.sum
    funext n
    exact (hrec n).symm
  have hall : G = Measure.dirac (0 : ℝ) + ν.conv G := by
    rw [hshift, hG, ← h0]
    ext S hS
    rw [Measure.sum_apply _ hS, Measure.add_apply, Measure.sum_apply _ hS]
    exact tsum_eq_zero_add' ENNReal.summable
  have hconv0 : (ν.conv G) (Iic (0 : ℝ)) = 0 := by
    rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iic]
    rw [Measure.prod_apply (measurableSet_Iic.preimage (by fun_prop))]
    apply lintegral_eq_zero_of_ae_eq_zero
    have hνae : ∀ᵐ x ∂ν, 0 < x := by
      rw [ae_iff]
      simpa only [not_lt] using (show ν {x : ℝ | x ≤ 0} = 0 from hν)
    filter_upwards [hνae] with x hx
    apply le_antisymm _ bot_le
    change G _ ≤ 0
    rw [← hGs]
    apply measure_mono
    intro y hy
    change x + y ≤ 0 at hy
    change y < 0
    linarith
  have hres : (ν.conv G).restrict (Ioi (0 : ℝ)) = ν.conv G := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa only [mem_Ioi, not_lt] using (show (ν.conv G) {x : ℝ | x ≤ 0} = 0 from hconv0)
  have hGres : G.restrict (Ioi (0 : ℝ)) = ν.conv G := by
    nth_rw 1 [hall]
    rw [Measure.restrict_add, restrict_dirac, hres]
    simp
  constructor
  · rw [Measure.restrict_smul, hGres, Measure.conv_smul_right]
  · rw [Measure.restrict_smul, hGres]
    nth_rw 1 [hall]
    exact smul_add _ _ _


