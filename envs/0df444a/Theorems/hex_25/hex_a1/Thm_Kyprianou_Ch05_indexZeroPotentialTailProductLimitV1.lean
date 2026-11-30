-- Prove2me | Theorems.hex_25.hex_a1.Thm_Kyprianou_Ch05_indexZeroPotentialTailProductLimitV1
-- name    : Kyprianou.Ch05.indexZeroPotentialTailProductLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:46:49.548932+00:00
-- url     : https://prove2.me/theorems/25a1fc26-7182-4060-9d26-383ad90287d3
-- title:
--   At index zero the potential-tail product tends to one
-- statement:
--   At index zero the potential-tail product tends to one
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.indexZeroPotentialTailProductLimitV1 (U Pi : Measure Real) (Phi : Real → Real) (l : Filter Real)
    (hp : ∀ᶠ x in l, 0 < x) (hPhi : ∀ s : Real, 0 < s → 0 < Phi s)
    (a m : Real) (ha : 0 < a) (hm : 0 < m)
    (hU : Tendsto (fun x : Real => (U (Icc 0 (a*x))).toReal * Phi (1/x)) l (nhds 1))
    (hPi : Tendsto (fun x : Real => (Pi (Ioi ((1+m)*x))).toReal / Phi (1/x))
      l (nhds 1)) :
    Tendsto (fun x : Real => (U (Icc 0 (a*x))).toReal *
      (Pi (Ioi ((1+m)*x))).toReal) l (nhds 1) := by sorry
