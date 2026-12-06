-- Prove2me | Theorems.hex_45.hex_51.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedStateLawV1
-- name    : Kyprianou.Ch09.B1.sourceRussianStoppedStateLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:22:25.074562+00:00
-- url     : https://prove2.me/theorems/45515b3a-61f2-5f0c-a6e4-7876eb426301
-- title:
--   Original-measure stopped state and independent future increments
-- statement:
--   The finite stopped position and running maximum have a product law with the future increments when the true source strong Markov property is used.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_de.hex_55.Thm_Kyprianou_Ch09_B1_sourceBoundedStoppedPositionMaximumMeasurableV1
import Theorems.hex_eb.hex_95.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedRewardAEMeasurableV1
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_f2.hex_15.Thm_Kyprianou_Ch04_ito43_levy_joint_version
import Theorems.hex_01.hex_c7.Thm_Kyprianou_Ch06_strictPassageStoppedObservableJointLaw
import Mathlib.Probability.Process.Stopping
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- Strong Markov at an a.s.-finite source stop, with the genuine stopped
time, position and running maximum as the past state. -/

theorem Kyprianou.Ch09.B1.sourceRussianStoppedStateLawV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleFiniteStop P F τ) :
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let U := fun w => (T w, X (T w) w, max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w))
    let V := fun w u => X (T w + u) w - X (T w) w
    Measurable U ∧ Measurable V ∧
      P.map (fun w => (U w, V w)) = (P.map U).prod (P.map (fun w t => X t w)) := by sorry
