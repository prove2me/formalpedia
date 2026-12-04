-- Prove2me | Theorems.hex_3f.hex_91.Thm_originalPureJumpLevyCountProfileOnBoundedWindowV1
-- name    : originalPureJumpLevyCountProfileOnBoundedWindowV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:32:30.522183+00:00
-- url     : https://prove2.me/theorems/3f911b07-0887-5614-a43b-7c18735375ee
-- title:
--   Original pure-jump Lévy paths have the exact bounded-window Poisson count profile
-- statement:
--   For a real Lévy process with no Gaussian component, the law of the intrinsic marked jump counts of any countable family of Borel subsets of a bounded positive-time separated mark box equals the corresponding count profile law of a Poisson random measure with the prescribed Lévy intensity.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_04.hex_0f.Thm_traceSubtypeLawEqOfAmbientMapLawEqV1
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1
import Theorems.hex_2e.hex_ed.Thm_MeasureTheory_Filtration_predictable_le_prod
import Theorems.hex_39.hex_08.Thm_nullMeasurableSectionEncardThresholdV1
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
import Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_realSourceWholePathLawEq
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Theorems.hex_82.hex_8b.Thm_Kyprianou_Ch04_exercise45KLSCanonicalUniformDriverV1
import Theorems.hex_43.hex_6a.Thm_Kyprianou_Ch04_exercise45KLSCanonicalPhysicalWindowEqV1
import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem originalPureJumpLevyCountProfileOnBoundedWindowV1
    {Ω I : Type} [MeasurableSpace Ω] [Countable I]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (b : ℝ) (ν : Measure ℝ) [SigmaFinite ν]
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTrip : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b 0 ν)
    (T : NNReal) :
    ∃ (Ω' : Type) (m : MeasurableSpace Ω'), letI : MeasurableSpace Ω' := m
      ∃ (Q : Measure Ω') (hq : IsProbabilityMeasure Q), letI : IsProbabilityMeasure Q := hq
        ∃ N : PoissonRandomMeasure.{0,0,0} Q ν,
          ∀ (S : Set ℝ), MeasurableSet S →
            (∃ a : ℝ, 0 < a ∧ S ⊆ {z : ℝ | a < |z|}) →
            ∀ B : I → Set (ℝ × ℝ), (∀ i, MeasurableSet (B i)) →
              (∀ i, B i ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ S) →
              P.map (fun w i => pathJumpMeasure X
                  (fun t v => Function.leftLim (fun s => X s v) t) w (B i)) =
                Q.map (fun w i => N.N w (B i)) := by sorry
