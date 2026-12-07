-- Prove2me | solution 1 for Kyprianou.Ch10.Round10.expNegExtended_specs
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T16:44:59.66405+00:00
-- url     : https://prove2.me/submissions/d8db5876-16fd-472a-a086-3c55cf3b4ef8

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The value facts of the extended exponential that carries the extinction
probability: at the zero parameter it is one, at the infinite parameter it is
zero, it is never negative, and on a strictly positive finite parameter it is
strictly between zero and one. -/
theorem solution :
    ∀ v : ℝ≥0∞,
      Kyprianou.Ch10.Immigration.expNegExtended 0 = 1 ∧
      Kyprianou.Ch10.Immigration.expNegExtended (⊤ : ℝ≥0∞) = 0 ∧
      (∀ w : ℝ≥0∞, 0 ≤ Kyprianou.Ch10.Immigration.expNegExtended w) ∧
      (0 < v → v < (⊤ : ℝ≥0∞) →
        0 < Kyprianou.Ch10.Immigration.expNegExtended v ∧
        Kyprianou.Ch10.Immigration.expNegExtended v < 1) := by
  intro v
  constructor
  · simp [Kyprianou.Ch10.Immigration.expNegExtended]
  · constructor
    · simp [Kyprianou.Ch10.Immigration.expNegExtended]
    · constructor
      · intro w
        by_cases hw : w = (⊤ : ℝ≥0∞)
        · simp [Kyprianou.Ch10.Immigration.expNegExtended, hw]
        · unfold Kyprianou.Ch10.Immigration.expNegExtended
          rw [if_neg hw]
          exact le_of_lt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      · intro hv0 hvt
        have hne : v ≠ (⊤ : ℝ≥0∞) := ne_of_lt hvt
        have hne0 : v ≠ 0 := ne_of_gt hv0
        have htoReal : 0 < v.toReal := ENNReal.toReal_pos hne0 hne
        unfold Kyprianou.Ch10.Immigration.expNegExtended
        rw [if_neg hne]
        constructor
        · rw [ENNReal.ofReal_pos]
          exact Real.exp_pos _
        · rw [ENNReal.ofReal_lt_one]
          exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr htoReal)
