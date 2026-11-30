-- Prove2me | Theorems.hex_37.hex_92.Thm_Kyprianou_Ch06_Bridges_normalisationObservables
-- name    : Kyprianou.Ch06.Bridges.normalisationObservables
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:43:26.690104+00:00
-- url     : https://prove2.me/theorems/37923c45-a56b-5321-8f7a-cb61e31fa44a
-- title:
--   normalisationObservables
-- statement:
--   All Chapter 6 entrance, running maximum, drawdown and contact observables are invariant on the single full-probability normalisation event.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.normalisationObservables
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (h : Kyprianou.Ch06.IsRealLevyProcess P X) :
    let Y : NNReal → Ω → ℝ := fun t w => if t = 0 then 0 else X t w
    ∀ᵐ w ∂P, (∀ x B, Kyprianou.Ch06.firstEntranceTime Y x B w =
      Kyprianou.Ch06.firstEntranceTime X x B w) ∧
      (∀ t, Kyprianou.Ch06.runningMaximum Y t w = Kyprianou.Ch06.runningMaximum X t w) ∧
      (∀ t, Kyprianou.Ch06.drawdown Y t w = Kyprianou.Ch06.drawdown X t w) ∧
      Kyprianou.Ch06.MaximumContactTimes Y w = Kyprianou.Ch06.MaximumContactTimes X w := by
  sorry
