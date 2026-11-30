-- Prove2me | solution 1 for setLIntegral_Ioc_le_length_mul_sup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:54:38.737565+00:00
-- url     : https://prove2.me/submissions/16c9f5a0-2c00-4b5f-a32b-e2f614237446

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {f : ℝ → ℝ≥0∞} {a b : ℝ} {M : ℝ≥0∞}
    (hf : ∀ x ∈ Set.Ioc a b, f x ≤ M) :
    ∫⁻ x in Set.Ioc a b, f x ≤ ENNReal.ofReal (b - a) * M := by
  calc ∫⁻ x in Set.Ioc a b, f x
      ≤ ∫⁻ x in Set.Ioc a b, M := setLIntegral_mono' measurableSet_Ioc hf
    _ = M * volume (Set.Ioc a b) := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    _ = M * ENNReal.ofReal (b - a) := by congr 1; rw [Real.volume_Ioc]
    _ = ENNReal.ofReal (b - a) * M := mul_comm _ _
