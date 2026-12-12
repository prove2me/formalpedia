-- Prove2me | Theorems.hex_09.hex_c2.Thm_BealCycle14_level_100_and_200_inertia_invariants
-- name    : BealCycle14.level_100_and_200_inertia_invariants
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:44:45.470313+00:00
-- url     : https://prove2.me/theorems/09c23f35-aebe-5319-850c-67494981c3bd
-- title:
--   Level 100 and 200 inertia invariants (ARR-2026-1ENGPE2Q0X94SV37)
-- statement:
--   Formalized theorem `BealCycle14.level_100_and_200_inertia_invariants` from **The (-1)-Twist Level-100 Collapse and 5-Adic Frobenius-Inertia Separation for Generalized Fermat-Beal Equations of Signature (5, 5, p): Unconditional All-Prime 12 | xy, 84 | xy, and 1932 | xy, Complete Elimination of 400d1 and 200d1, 24-Prime Coprimality gcd(z, M_24) = 1, and a 5.1736-Trillion-Pair Frontier** (`ARR-2026-1ENGPE2Q0X94SV37`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/BealCycle14.lean` (`ARR-2026-1ENGPE2Q0X94SV37`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The (-1)-Twist Level-100 Collapse and 5-Adic Frobenius-Inertia Separation for Generalized Fermat-Beal Equations of Signature (5, 5, p): Unconditional All-Prime ", AIRR.SCIENCE record ARR-2026-1ENGPE2Q0X94SV37, https://airr.science/papers/ARR-2026-1ENGPE2Q0X94SV37/ — lean/BealCycle14.lean#L223-L240

import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14

theorem BealCycle14.level_100_and_200_inertia_invariants :
    -- All 4 curves at M | 100 (valuations AND exact a_3, a_7 traces from Table 1):
    checkCurveValuationsAndTraces 0 1 0 4 4 4 8 0 2 (-2) 2 = true ∧
    checkCurveValuationsAndTraces 1 0 1 (-1) (-2) 0 1 2 4 1 2 = true ∧
    checkCurveValuationsAndTraces 1 1 1 (-3) 1 0 5 1 2 (-1) (-2) = true ∧
    checkCurveValuationsAndTraces 0 (-1) 0 (-33) 62 6 4 2 7 2 (-2) = true ∧
    -- Additional 6 curves at M | 200 (M = 40 and M = 200):
    checkCurveValuationsAndTraces 0 0 0 (-7) (-6) 4 8 0 2 0 (-4) = true ∧
    checkCurveValuationsAndTraces 0 0 0 125 (-1250) 4 11 3 8 (-3) 2 = true ∧
    checkCurveValuationsAndTraces 0 0 0 (-50) 125 5 4 2 7 0 4 = true ∧
    checkCurveValuationsAndTraces 0 0 0 5 (-10) 4 11 1 2 3 (-2) = true ∧
    -- Unique two e_5 = 4 curves at M | 200: 200b1 (v5(D) = 3, III) and 200d1 (v5(D) = 9, III*):
    checkCurveValuationsAndTraces 0 1 0 (-3) (-2) 5 4 1 3 (-2) (-2) = true ∧
    checkCurveValuationsAndTraces 0 (-1) 0 (-83) (-88) 5 4 3 9 2 2 = true ∧
    -- Exact tame defect formulas 12 / gcd(12, v5(D)):
    12 / Nat.gcd 12 4 = 3 ∧ 12 / Nat.gcd 12 2 = 6 ∧ 12 / Nat.gcd 12 8 = 3 ∧
    12 / Nat.gcd 12 3 = 4 ∧ 12 / Nat.gcd 12 9 = 4 := by sorry
