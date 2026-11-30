-- Prove2me | Theorems.hex_43.hex_13.Thm_Kyprianou_Ch05_renewalBackwardIntervalLimitV1
-- name    : Kyprianou.Ch05.renewalBackwardIntervalLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:15:46.734901+00:00
-- url     : https://prove2.me/theorems/431347f5-8f26-437a-bf24-6e104f50253c
-- title:
--   Renewal local increment limit under fixed reflection of the window
-- statement:
--   Renewal local increment limit under fixed reflection of the window
-- source:
--   Kyprianou (2006), Theorem 5.7.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.renewalBackwardIntervalLimitV1
    (U : Measure Real) (mu : Real)
    (h : ∀ y : Real, 0 < y →
      Tendsto (fun x : Real => (U (Ioc x (x+y))).toReal) atTop (nhds (y/mu)))
    (a b : Real) (hab : a < b) :
    Tendsto (fun x : Real => (U (Ioc (x-b) (x-a))).toReal)
      atTop (nhds ((b-a)/mu)) := by sorry
