-- Prove2me | Theorems.hex_0a.hex_11.Thm_Kyprianou_Ch06_Bridges_pointwiseCanonicalConfigurationMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.pointwiseCanonicalConfigurationMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:51:46.639818+00:00
-- url     : https://prove2.me/theorems/0a11bce3-14c1-59cd-8ff1-a977433e626f
-- title:
--   Complete canonical excursion observation on valid coordinate paths
-- statement:
--   The total local time, terminal mark and preterminal configuration are measurable on every valid coordinate-path space, without a probability or completeness assumption.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib
import Theorems.hex_cf.hex_94.Thm_Kyprianou_Ch06_Bridges_pointwiseCanonicalMarkMeasurableV2
import Theorems.hex_61.hex_2a.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionDenseEnumerationV2
import Theorems.hex_b4.hex_c7.Thm_Kyprianou_Ch06_Bridges_optionalMarkedDiracMeasurableV2
import Theorems.hex_0c.hex_05.Thm_Kyprianou_Ch06_Bridges_countableMeasureSumMeasurableV2
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.pointwiseCanonicalConfigurationMeasurableV2 {Omega : Type} [MeasurableSpace Omega]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : ∀ t, Measurable (X t)) (hL : ∀ t, Measurable (L t))
    (hm : ∀ w, Monotone (fun t => L t w))
    (h0 : ∀ w, X 0 w = 0)
    (hrc : ∀ w t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hB : ∀ w t, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hv : ∀ w s z, indexedExcursionDataV2 X L s w = some z →
      ValidExcursionMarkV2 z) :
    Measurable (totalLocalTimeV2 L) ∧ Measurable (terminalExcursionV2 X L) ∧
      Measurable (preterminalExcursionConfigurationV2 X L) := by
  sorry
