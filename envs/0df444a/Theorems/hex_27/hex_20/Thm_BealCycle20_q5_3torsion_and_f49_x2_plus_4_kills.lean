-- Prove2me | Theorems.hex_27.hex_20.Thm_BealCycle20_q5_3torsion_and_f49_x2_plus_4_kills
-- name    : BealCycle20.q5_3torsion_and_f49_x2_plus_4_kills
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:08:43.576503+00:00
-- url     : https://prove2.me/theorems/27200565-248b-5113-be16-ed62153ce993
-- title:
--   Q5 3torsion and f49 x2 plus 4 kills: ! ### Theorem 4: Universal q = 5 Kill & F_7-Irreducibility of X^2 + 4 (Killing All 6 Non-Eisenstein Blocks)
-- statement:
--   ! ### Theorem 4: Universal q = 5 Kill & F_7-Irreducibility of X^2 + 4 (Killing All 6 Non-Eisenstein Blocks)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle20.q5_3torsion_and_f49_x2_plus_4_kills` from `BealCycle20.lean` (`ARR-2026-1W1XE3KRCY8648PY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "505-Dimensional Sturm-Bound Eisenstein Reducibility on S_2(Gamma_0(4563))^+ mod 7, Resolution of x^{7r} + y^{7s} = 13^k z^3 (2 | xy) Beyond Bennett-Vatsal-Yazda", AIRR.SCIENCE record ARR-2026-1W1XE3KRCY8648PY, https://airr.science/papers/ARR-2026-1W1XE3KRCY8648PY/ — BealCycle20.lean#L98-L128

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem BealCycle20.q5_3torsion_and_f49_x2_plus_4_kills (a5 x : Int)
    (hhasse : a5 * a5 ≤ 20) (htors : (6 - a5) % 3 = 0) :
    (a5 % 7 ≠ 2 ∧ a5 % 7 ≠ 5 ∧ (6 : Int) % 7 ≠ 2 ∧ (6 : Int) % 7 ≠ 5 ∧
     (-6 : Int) % 7 ≠ 2 ∧ (-6 : Int) % 7 ≠ 5) ∧
    (x * x + 4) % 7 ≠ 0 := by sorry
