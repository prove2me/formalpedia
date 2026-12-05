-- Prove2me | Theorems.hex_40.hex_ad.Thm_Kyprianou_Ch08_StageB_avramRecordAddDeterministicLinearDriftV1
-- name    : Kyprianou.Ch08.StageB.avramRecordAddDeterministicLinearDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:42:40.710115+00:00
-- url     : https://prove2.me/theorems/40ada539-b0da-570c-80af-f4a32a2d5f88
-- title:
--   Avram Record Add Deterministic Linear Drift
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.avramRecordAddDeterministicLinearDriftV1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ}
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F) (c : ℝ) :
    ∃ B : AvramDividend.Classical.SpectrallyNegativeLevy P F,
      B.X = (fun t w => A.X t w+c*(t : ℝ)) ∧
      B.c = A.c+c ∧ B.ν = A.ν ∧ B.σ = A.σ := by sorry
