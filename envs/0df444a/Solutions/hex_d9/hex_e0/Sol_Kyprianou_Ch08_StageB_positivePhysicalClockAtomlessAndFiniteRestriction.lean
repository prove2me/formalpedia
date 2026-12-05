-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positivePhysicalClockAtomlessAndFiniteRestriction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:17:59.801093+00:00
-- url     : https://prove2.me/submissions/808bd19a-d20a-4248-ba21-656b401d5b82

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false

/-- Positive physical time pushed to nonnegative real time is atomless;
    restricting this clock at a finite horizon agrees with pushing
    forward ordinary Lebesgue measure on the corresponding real interval. -/
theorem solution :
    let ν := ((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal
    NullSingletonClass ν ∧
      ∀ H : ℝ≥0, ν.restrict (Iic H) =
        ((volume : Measure ℝ).restrict (Icc 0 (H : ℝ))).map Real.toNNReal := by
  dsimp only
  constructor
  · constructor
    intro a
    rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton a),
      Measure.restrict_apply ((measurableSet_singleton a).preimage measurable_real_toNNReal)]
    apply measure_mono_null _ (measure_singleton (a : ℝ))
    intro x hx
    have hx0 : 0 ≤ x := hx.2
    have hxa : Real.toNNReal x = a := hx.1
    change x = (a : ℝ)
    rw [← hxa, Real.coe_toNNReal _ hx0]
  · intro H
    rw [Measure.restrict_map measurable_real_toNNReal measurableSet_Iic,
      Measure.restrict_restrict (measurableSet_Iic.preimage measurable_real_toNNReal)]
    have hs : Real.toNNReal ⁻¹' (Iic H) ∩ Ici 0 = Icc 0 (H : ℝ) := by
      ext x
      simp [Real.toNNReal_le_iff_le_coe, and_comm]
    rw [hs]
