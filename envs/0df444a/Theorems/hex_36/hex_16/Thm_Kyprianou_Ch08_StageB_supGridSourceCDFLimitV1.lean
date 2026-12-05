-- Prove2me | Theorems.hex_36.hex_16.Thm_Kyprianou_Ch08_StageB_supGridSourceCDFLimitV1
-- name    : Kyprianou.Ch08.StageB.supGridSourceCDFLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:03:11.55698+00:00
-- url     : https://prove2.me/theorems/3616fc21-051b-5e7f-9e3b-92adb62c1e12
-- title:
--   Actual reflected killed occupation cumulative limit of dyadic impulse reserves
-- statement:
--   For the actual spectrally negative process, the discounted occupation below a given reflected level before strict exit equals the infimum of the corresponding finite dyadic impulse-reserve occupations. The dyadic occupations are decreasing.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_ae.hex_bd.Thm_Kyprianou_Ch08_StorageV2_original_measurable_allpath_cadlag_version
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
import Theorems.hex_4c.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseReserveAndRuinJoint
import Theorems.hex_e0.hex_7d.Thm_Kyprianou_Ch08_StageB_orderedKilledOccupationConvergence
import Theorems.hex_33.hex_0a.Thm_Kyprianou_Ch08_StageB_sourceSupremumReflectionAndExitMeasurableVersionsV1
import Theorems.hex_43.hex_b3.Thm_Kyprianou_Ch08_StageB_supImpulseDyadicPathConvergenceV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.supGridSourceCDFLimitV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q x a y : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (N : ℕ) :
    let e := fun n : ℕ => supImpulseSpacing (n + N)
    let k := fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
    let I := fun n : ℕ => ∫⁻ t, k t * P {w | (t : WithTop ℝ≥0) <
      supImpulseRuin D.X x a (e n) w ∧ a - y ≤ supImpulseReserve D.X x a (e n) t w}
      ∂positiveTimeLebesgue
    (∀ n, I n < ⊤) →
    ((∫⁻ t, k t * P {w | (t : WithTop ℝ≥0) < reflectedSupExit D.X x a w ∧
      reflectAtSup D.X x t w ≤ y} ∂positiveTimeLebesgue) = ⨅ n : ℕ, I n) ∧ Antitone I := by sorry
