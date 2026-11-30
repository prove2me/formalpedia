-- Prove2me | Theorems.hex_2c.hex_76.Thm_Kyprianou_Ch06_Bridges_bivariateSubordinatorChronologicalNoFixedJumpV2
-- name    : Kyprianou.Ch06.Bridges.bivariateSubordinatorChronologicalNoFixedJumpV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:08:22.673394+00:00
-- url     : https://prove2.me/theorems/2c76ab08-cf97-5b9f-b0d8-c708963fe8ba
-- title:
--   No deterministic jump in chronological coordinate of a bivariate subordinator
-- statement:
--   For every deterministic strictly positive time, the chronological coordinate of a bivariate subordinator is almost surely continuous from the left.
-- source:
--   Kyprianou (2006), Theorems 6.10 and 6.15

import Mathlib
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Theorems.hex_25.hex_06.Thm_Kyprianou_Ch04_ito43_levy_matching_limits
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.bivariateSubordinatorChronologicalNoFixedJumpV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : NNReal → Omega → NNReal × NNReal)
    (hS : IsBivariateSubordinator P S) (t : NNReal) (ht : 0 < t) :
    ∀ᵐ w ∂P, ContinuousWithinAt (fun r => (S r w).1) (Iio t) t := by
  sorry
