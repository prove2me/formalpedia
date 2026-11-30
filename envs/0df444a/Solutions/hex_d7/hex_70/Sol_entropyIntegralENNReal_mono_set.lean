-- Prove2me | solution 1 for entropyIntegralENNReal_mono_set
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:24.009826+00:00
-- url     : https://prove2.me/submissions/002e0581-aece-4e81-aa42-3f9a89e0519e

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_b5.hex_78.Thm_dudleyIntegrand_mono_set

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s₁ s₂ : Set A} {D : ℝ}
    (hsub : s₁ ⊆ s₂)
    (hfin : ∀ eps, 0 < eps → eps ≤ D → coveringNumber eps s₂ < ⊤) :
    entropyIntegralENNReal s₁ D ≤ entropyIntegralENNReal s₂ D := by
  unfold entropyIntegralENNReal
  apply setLIntegral_mono' measurableSet_Ioc
  intro eps heps
  exact dudleyIntegrand_mono_set hsub (hfin eps heps.1 heps.2)
