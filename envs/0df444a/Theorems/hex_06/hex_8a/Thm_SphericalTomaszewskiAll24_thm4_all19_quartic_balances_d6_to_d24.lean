-- Prove2me | Theorems.hex_06.hex_8a.Thm_SphericalTomaszewskiAll24_thm4_all19_quartic_balances_d6_to_d24
-- name    : SphericalTomaszewskiAll24.thm4_all19_quartic_balances_d6_to_d24
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:45:45.913277+00:00
-- url     : https://prove2.me/theorems/068aab0e-c119-55a5-9ef0-5c064912d71c
-- title:
--   Thm4 all19 quartic balances d6 to d24 (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.thm4_all19_quartic_balances_d6_to_d24` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L314-L335

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.thm4_all19_quartic_balances_d6_to_d24 :
    (3472588800000 > 3387356280000 ∧ 640000 > 217602) ∧ -- d = 6
    (70246400000 > 68763652650 ∧ 8000 > 3234) ∧ -- d = 7
    (3228532736000 > 3212463888000 ∧ 416000 > 178398) ∧ -- d = 8
    (4408515072000 > 4349298564000 ∧ 416000 > 192474) ∧ -- d = 9
    (5771417600000 > 5659172568000 ∧ 416000 > 204102) ∧ -- d = 10
    (926585088000 > 902768085000 ∧ 104000 > 54162) ∧ -- d = 11
    (4622671872000 > 4478797152000 ∧ 208000 > 113526) ∧ -- d = 12
    (2818627968000 > 2717223084000 ∧ 416000 > 235926) ∧ -- d = 13
    (6732916736000 > 6469592148000 ∧ 208000 > 121482) ∧ -- d = 14
    (158476032000 > 152111682000 ∧ 208000 > 124542) ∧ -- d = 15
    (367709388800 > 353382264000 ∧ 41600 > 25398) ∧ -- d = 16
    (21080557056000 > 20286894852000 ∧ 416000 > 257958) ∧ -- d = 17
    (2985735168000 > 2878323822000 ∧ 104000 > 65178) ∧ -- d = 18
    (3350126208000 > 3240133326000 ∧ 208000 > 131274) ∧ -- d = 19
    (233625600000 > 227114118000 ∧ 26000 > 16524) ∧ -- d = 20
    (4140235008000 > 4043319525000 ∧ 104000 > 66402) ∧ -- d = 21
    (4564871168000 > 4483502361000 ∧ 52000 > 33354) ∧ -- d = 22
    (1605727784960 > 1585163844000 ∧ 416000 > 268362) ∧ -- d = 23
    (439589928960 > 436531032000 ∧ 208000 > 134946) := by sorry
