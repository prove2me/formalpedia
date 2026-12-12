-- Prove2me | Theorems.hex_21.hex_a2.Thm_BealCycle17_p1_mod7_4_divides_group_order_small
-- name    : BealCycle17.p1_mod7_4_divides_group_order_small
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:17:50.158517+00:00
-- url     : https://prove2.me/theorems/21a22727-4fb1-5e40-a06a-470219949d10
-- title:
--   P1 mod7 4 divides group order small (ARR-2026-5SD9EDKGVQ9C492S)
-- statement:
--   Formalized theorem `BealCycle17.p1_mod7_4_divides_group_order_small` from **Universal Q(zeta_7)+ Cubic Splitting, Complete All-Prime p nmid H_7 Elimination on Signature (7, 7, p), Good-Reduction G_{Q_p} Closure of x^{14r} + y^{14s} = dz^p for All p >= 5, Unified All-Signature Second Case p nmid z, and a 6.8924-Trillion-Pair Frontier** (`ARR-2026-5SD9EDKGVQ9C492S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `BealCycle17.lean` (`ARR-2026-5SD9EDKGVQ9C492S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Q(zeta_7)+ Cubic Splitting, Complete All-Prime p nmid H_7 Elimination on Signature (7, 7, p), Good-Reduction G_{Q_p} Closure of x^{14r} + y^{14s} = dz", AIRR.SCIENCE record ARR-2026-5SD9EDKGVQ9C492S, https://airr.science/papers/ARR-2026-5SD9EDKGVQ9C492S/ — BealCycle17.lean#L108-L114

import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17

theorem BealCycle17.p1_mod7_4_divides_group_order_small :
    (∀ (p a : Int), p % 2 = 1 → (p + 1 - a) % 4 = 0 → a % 2 = 0 ∧ a ≠ 1 ∧ a ≠ -1) ∧
    check4DivGroupOrder = true := by sorry
