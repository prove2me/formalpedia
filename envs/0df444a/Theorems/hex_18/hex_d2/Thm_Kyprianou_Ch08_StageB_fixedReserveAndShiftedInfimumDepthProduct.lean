-- Prove2me | Theorems.hex_18.hex_d2.Thm_Kyprianou_Ch08_StageB_fixedReserveAndShiftedInfimumDepthProduct
-- name    : Kyprianou.Ch08.StageB.fixedReserveAndShiftedInfimumDepthProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:06:04.928853+00:00
-- url     : https://prove2.me/theorems/18d2edd4-7472-52c6-96be-d41c9cccf980
-- title:
--   Fixed reserve is independent of its future infimum at an independent horizon
-- statement:
--   The reserve at a fixed time and the depth of the shifted future infimum up to an independent finite horizon have product law, with depth law given by the original-path infimum at that horizon.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_01.hex_ad.Thm_Kyprianou_Ch08_StageB_fixedReserveAndFutureIncrementPathProduct
import Theorems.hex_97.hex_0a.Thm_Kyprianou_Ch08_StageB_rawPathInclusiveDepthObservable
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Mathlib.MeasureTheory.Measure.Prod

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- An independent horizon can be adjoined to the full future path:
    the current reserve and the future depth are independent, with
    the depth distributed as the original-path depth at that horizon. -/

theorem Kyprianou.Ch08.StageB.fixedReserveAndShiftedInfimumDepthProduct {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (X : SpectrallyNegativeLevy P F) (s : ℝ≥0)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    let A : Ω × ℝ → ℝ := fun p => -sInf {y : ℝ | ∃ t : ℝ≥0,
      t ≤ p.2.toNNReal ∧ y = X.X t p.1}
    let B : Ω × ℝ → ℝ := fun p => -sInf {y : ℝ | ∃ t : ℝ≥0,
      t ≤ p.2.toNNReal ∧ y = X.X (s+t) p.1 - X.X s p.1}
    Measurable A ∧ Measurable B ∧
      Measure.map (fun p : Ω × ℝ => (X.X s p.1, B p)) (P.prod μ) =
        (P.map (X.X s)).prod ((P.prod μ).map A) := by sorry
