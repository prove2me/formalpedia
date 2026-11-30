-- Prove2me | solution 1 for metricEntropy_mono_set
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:55:00.394536+00:00
-- url     : https://prove2.me/submissions/8e2e8e66-751d-4f83-b7bd-f8bf632132c9

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_30.hex_35.Thm_metricEntropyOfNat_mono
import Theorems.hex_1e.hex_85.Thm_coveringNumber_mono_set


set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {eps : ℝ} {s t : Set A}
    (h : s ⊆ t) (hfin : coveringNumber eps t < ⊤) : metricEntropy eps s ≤ metricEntropy eps t := by
  unfold metricEntropy
  have hcov := coveringNumber_mono_set h (eps := eps)
  have hfin_s : coveringNumber eps s < ⊤ := lt_of_le_of_lt hcov hfin
  split
  · rename_i hs
    rw [hs] at hfin_s
    exact absurd rfl (ne_of_lt hfin_s)
  · split
    · rename_i ns hs ht
      rw [ht] at hfin
      exact absurd rfl (ne_of_lt hfin)
    · rename_i ns hs nt ht
      have hle : ns ≤ nt := by
        rw [hs, ht] at hcov
        exact WithTop.coe_le_coe.mp hcov
      exact metricEntropyOfNat_mono hle
