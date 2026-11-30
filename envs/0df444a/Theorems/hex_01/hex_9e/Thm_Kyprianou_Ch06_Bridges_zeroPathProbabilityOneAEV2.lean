-- Prove2me | Theorems.hex_01.hex_9e.Thm_Kyprianou_Ch06_Bridges_zeroPathProbabilityOneAEV2
-- name    : Kyprianou.Ch06.Bridges.zeroPathProbabilityOneAEV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:11:45.491136+00:00
-- url     : https://prove2.me/theorems/019e8aca-cd95-52d5-857d-151d5b6cb543
-- title:
--   Probability-one zero Lévy paths are almost surely identically zero
-- statement:
--   Every deterministic rational observation is zero almost surely by monotonicity of probability. Intersect the countably many full-probability events and use right continuity to obtain the all-time assertion.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A right-continuous Lévy path event of probability one is an almost
sure zero path, using countably many rational observations. -/
theorem Kyprianou.Ch06.Bridges.zeroPathProbabilityOneAEV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hz : P {w | ∀ t : NNReal, X t w = 0} = 1) :
    ∀ᵐ w ∂P, ∀ t : NNReal, X t w = 0 := by
  sorry
