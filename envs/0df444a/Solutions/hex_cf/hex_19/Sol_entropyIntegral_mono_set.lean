-- Prove2me | solution 1 for entropyIntegral_mono_set
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:10:14.82676+00:00
-- url     : https://prove2.me/submissions/5ffa0f41-d99d-4a90-90fb-acff6bdba99e

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_d7.hex_70.Thm_entropyIntegralENNReal_mono_set

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s₁ s₂ : Set A} {D : ℝ}
    (hsub : s₁ ⊆ s₂)
    (hfin : ∀ eps, 0 < eps → eps ≤ D → coveringNumber eps s₂ < ⊤)
    (hfinite₂ : entropyIntegralENNReal s₂ D ≠ ⊤) :
    entropyIntegral s₁ D ≤ entropyIntegral s₂ D := by
  unfold entropyIntegral
  have hfinite₁ : entropyIntegralENNReal s₁ D ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite₂ (entropyIntegralENNReal_mono_set hsub hfin)
  rw [ENNReal.toReal_le_toReal hfinite₁ hfinite₂]
  exact entropyIntegralENNReal_mono_set hsub hfin
