-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.positiveRateExponentialHorizonFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:38:36.941814+00:00
-- url     : https://prove2.me/submissions/0aa1f7d5-8d16-4796-9112-22249d09f96e

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A genuine positive-rate exponential clock lies strictly between zero
and the point at infinity almost surely. -/
theorem solution (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M]
    (q : ℝ) (hq : 0 < q)
    (hM : ∀ s : ℝ≥0, M (Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ)))) :
    ∀ᵐ u ∂M, 0 < u ∧ u ≠ ⊤ := by
  have hPos : ∀ᵐ u ∂M, 0 < u := by
    have hOne : M (Ioi ((0 : ℝ≥0) : WithTop ℝ≥0)) = 1 := by
      rw [hM]
      simp
    have h := (ae_mem_iff_measure_eq (μ := M)
      (measurableSet_Ioi (a := ((0 : ℝ≥0) : WithTop ℝ≥0))).nullMeasurableSet).mpr
      (hOne.trans (measure_univ (μ := M)).symm)
    exact h
  have ht : M ({(⊤ : WithTop ℝ≥0)} : Set (WithTop ℝ≥0)) = 0 := by
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    have hLe (r : ℝ) (hr : 0 ≤ r) :
        M.real {(⊤ : WithTop ℝ≥0)} ≤ Real.exp (-q * r) := by
      have hSub : {(⊤ : WithTop ℝ≥0)} ⊆ Ioi (r.toNNReal : WithTop ℝ≥0) := by
        intro u hu
        rw [Set.mem_singleton_iff.mp hu]
        exact WithTop.coe_lt_top _
      refine (measureReal_mono hSub).trans_eq ?_
      rw [Measure.real_def, hM, Real.coe_toNNReal _ hr, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    have ht : Tendsto (fun r : ℝ => Real.exp (-q * r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hq))
    exact le_antisymm (ge_of_tendsto ht ((eventually_ge_atTop (0 : ℝ)).mono hLe))
      measureReal_nonneg
  have hFinite : ∀ᵐ u ∂M, u ≠ ⊤ := by
    rw [ae_iff, show {u : WithTop ℝ≥0 | ¬u ≠ ⊤} = {⊤} by ext u; simp]
    exact ht
  exact hPos.and hFinite
