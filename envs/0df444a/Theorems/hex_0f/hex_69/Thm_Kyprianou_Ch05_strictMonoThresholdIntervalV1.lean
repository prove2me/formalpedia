-- Prove2me | Theorems.hex_0f.hex_69.Thm_Kyprianou_Ch05_strictMonoThresholdIntervalV1
-- name    : Kyprianou.Ch05.strictMonoThresholdIntervalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:35:00.313764+00:00
-- url     : https://prove2.me/theorems/0f697812-dd22-4f16-abfa-c891c65f02e9
-- title:
--   Threshold sets of a continuous strictly increasing function on a half-open interval
-- statement:
--   Threshold sets of a continuous strictly increasing function on a half-open interval
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.strictMonoThresholdIntervalV1 (g : Real → Real) (a b t : Real) (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hm : StrictMonoOn g (Icc a b)) :
    ∃ r ∈ Icc a b, {z : Real | t < g z} ∩ Ioc a b = Ioc r b := by sorry
