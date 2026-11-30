-- Prove2me | Theorems.hex_21.hex_b4.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionConfigurationCountableV2
-- name    : Kyprianou.Ch06.Bridges.preterminalExcursionConfigurationCountableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:46:23.383153+00:00
-- url     : https://prove2.me/theorems/21b46dc8-fe47-5c33-bd08-bbd19244255a
-- title:
--   Countability of canonical preterminal excursion marks
-- statement:
--   For arbitrary real paths and nonnegative clocks, the set of positive, preterminal inverse-clock labels carrying canonical marks, paired with their unique marks, is countable. Each such mark selects a nonempty open inverse-clock interval. Distinct labels select disjoint intervals because the left inverse supremum dominates every earlier inverse value. Separability yields countability. This supplies the deterministic countability clause of the corrected Theorem 6.15.
-- source:
--   Kyprianou (2006), Definitions 6.13–6.14 and Theorem 6.15, printed pp.154–157

import Mathlib.Topology.Order.Monotone
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Each indexed mark selects a disjoint nonempty inverse-clock interval. -/
theorem Kyprianou.Ch06.Bridges.preterminalExcursionConfigurationCountableV2 {Omega : Type}
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal) (w : Omega) :
    ({a : NNReal × ExcursionMarkV2 | 0 < a.1 ∧
      (a.1 : WithTop NNReal) < totalLocalTimeV2 L w ∧
      indexedExcursionV2 X L a.1 w = some a.2}).Countable := by
  sorry
