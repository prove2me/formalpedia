-- Prove2me | Theorems.hex_3b.hex_0a.Thm_Kyprianou_Ch08_StageB_bvActualZeroReturnAfterRuinGeometry
-- name    : Kyprianou.Ch08.StageB.bvActualZeroReturnAfterRuinGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:08:19.789101+00:00
-- url     : https://prove2.me/theorems/3b0acc56-d80c-5588-a421-f4d56a4b0d4d
-- title:
--   Actual zero return in positive-drift bounded variation is post-ruin upcrossing
-- statement:
--   For the actual positive-drift bounded-variation spectrally negative reserve, a finite strict ruin has a strictly negative reserve and positive-time return to zero occurs exactly when a finite strict ruin is followed by a positive level.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_2d.hex_d2.Thm_Kyprianou_Ch08_StageB_exponentialInfimumDepthCDFContinuousPositive
import Theorems.hex_18.hex_d2.Thm_Kyprianou_Ch08_StageB_fixedReserveAndShiftedInfimumDepthProduct
import Theorems.hex_e6.hex_77.Thm_Kyprianou_Ch08_StageB_positiveDiagonalNullOfIndependentContinuousCDF
import Theorems.hex_33.hex_2c.Thm_Kyprianou_Ch08_StageB_noZeroBeforeStrictRuinOfShiftedInfimumNull
import Theorems.hex_07.hex_38.Thm_Kyprianou_Ch08_StageB_firstZeroReturnAsStrictPostRuinUpcrossing
import Theorems.hex_bd.hex_95.Thm_Kyprianou_Ch08_StageB_bvZeroReserveUniqueStoppedRuinJump
import Theorems.hex_c8.hex_d5.Thm_Kyprianou_Ch04_exercise41PositiveDepartureV7
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB TopologicalSpace
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- The actual zero-return event in a positive-drift BV model occurs
    exactly when there is a finite initial strict ruin followed by
    a strict return to the positive half-line. -/

theorem Kyprianou.Ch08.StageB.bvActualZeroReturnAfterRuinGeometry {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F)
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (D : SpectrallyNegativeModel Ω P)
    (hEq : ∀ᵐ w ∂P, ∀ t, X.X t w = D.X t w)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X.X p.1 p.2))
    (hLeftM : Measurable (fun p : ℝ≥0 × Ω =>
      Function.leftLim (fun u => X.X u p.2) p.1)) :
    let τ : Ω → WithTop ℝ≥0 := fun w => sInf
      {u | ∃ t : ℝ≥0, u = (t : WithTop ℝ≥0) ∧ 0 < t ∧ X.X t w < 0}
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    (∀ᵐ w ∂P, τ w ≠ ⊤ → X.X (r w) w < 0) ∧
      (∀ᵐ w ∂P, (∃ t : ℝ≥0, 0 < t ∧ X.X t w = 0) ↔
        (τ w ≠ ⊤ ∧ ∃ u : ℝ≥0, 0 < u ∧ 0 < X.X (r w + u) w)) := by sorry
