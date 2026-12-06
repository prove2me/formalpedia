-- Prove2me | Theorems.hex_2b.hex_83.Thm_Kyprianou_Ch09_B1_sourceWriterContactFromClockV1
-- name    : Kyprianou.Ch09.B1.sourceWriterContactFromClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:21:54.573433+00:00
-- url     : https://prove2.me/theorems/2b83e213-4e92-5832-9f34-fbd6d9a71864
-- title:
--   Exact writer contact from the clock-supremum law
-- statement:
--   For the bounded-variation source, an atomless supremum at the independent exponential clock makes first reflected zero contact agree almost surely with the actual admissible strict upper entrance. The running maximum stays at its starting value up to that time.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_a4.hex_d3.Thm_Kyprianou_Ch09_B1_sourceWriterContactFromNoSupremumPlateauV1
import Theorems.hex_64.hex_bd.Thm_Kyprianou_Ch09_B1_sourceSupremumNoPlateauFromClockLawV1
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.Linarith

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1 Kyprianou.Ch08 Kyprianou.Ch08.StageB
set_option autoImplicit false

/-- Actual writer rule for Exercise 9.2(iii), including the regular boundary
at zero. The first strict upward entrance is used only as an almost-sure
representation, not substituted into the exercise's statement. -/

theorem Kyprianou.Ch09.B1.sourceWriterContactFromClockV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (J : Measure ℝ) (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (x q φ : ℝ) (hx : 0 ≤ x) (hq : 0 < q)
    (hM : AEMeasurable (fun p : Ω × ℝ => pathSupAt X (↑p.2.toNNReal : WithTop ℝ≥0) p.1)
      (P.prod (expMeasure q)))
    (hLaw : (P.prod (expMeasure q)).map
      (fun p : Ω × ℝ => pathSupAt X (↑p.2.toNNReal : WithTop ℝ≥0) p.1) = expMeasure φ) :
    let σ := fun w => sInf {v : WithTop ℝ≥0 | ∃ t : ℝ≥0,
      0 < t ∧ max x (pathSupAt X (↑t : WithTop ℝ≥0) w) - X t w = 0 ∧ v = (t : WithTop ℝ≥0)}
    AdmissibleStop F σ ∧
      ∀ᵐ w ∂P, σ w = tauPlus X x w ∧ (x = 0 → σ w = 0) ∧
        (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ w → max x (pathSupAt X (↑t : WithTop ℝ≥0) w) = x) ∧
        ∀ t : ℝ≥0, σ w = (t : WithTop ℝ≥0) → X t w = max x (pathSupAt X (↑t : WithTop ℝ≥0) w) := by sorry
