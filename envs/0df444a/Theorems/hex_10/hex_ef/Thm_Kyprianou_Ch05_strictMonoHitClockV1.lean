-- Prove2me | Theorems.hex_10.hex_ef.Thm_Kyprianou_Ch05_strictMonoHitClockV1
-- name    : Kyprianou.Ch05.strictMonoHitClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:16.225798+00:00
-- url     : https://prove2.me/theorems/10ef52ea-11f1-4a3e-8c2d-f5bca73f1550
-- title:
--   strictMonoHitClockV1
-- statement:
--   A strictly increasing path that hits a level at a finite time has its strict upward passage infimum equal to that time.
-- source:
--   Kyprianou (2006), Chapter 5, strict passage

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.strictMonoHitClockV1
    (f : NNReal → ℝ) (hf : StrictMono f) (s : NNReal) (x : ℝ)
    (hs : f s = x) :
    sInf ((fun t : NNReal => (t : ENNReal)) ''
      {t : NNReal | 0 < t ∧ x < f t}) = (s : ENNReal) := by sorry
