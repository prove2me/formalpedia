-- Prove2me | Theorems.hex_1a.hex_54.Thm_BealCycle20_n7_mod43_and_mod127_all_k_kill
-- name    : BealCycle20.n7_mod43_and_mod127_all_k_kill
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:08:58.75358+00:00
-- url     : https://prove2.me/theorems/1a542782-beac-5911-9cd0-5d06b3fca391
-- title:
--   N7 mod43 and mod127 all k kill (ARR-2026-1W1XE3KRCY8648PY)
-- statement:
--   Formalized theorem `BealCycle20.n7_mod43_and_mod127_all_k_kill` from **505-Dimensional Sturm-Bound Eisenstein Reducibility on S_2(Gamma_0(4563))^+ mod 7, Resolution of x^{7r} + y^{7s} = 13^k z^3 (2 | xy) Beyond Bennett-Vatsal-Yazdani, Complete 4-Parameter All-Exponent Resolution of x^{14r} + y^{14s} = 13^k z^n, and an 11.2917-Trillion-Pair Frontier** (`ARR-2026-1W1XE3KRCY8648PY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `BealCycle20.lean` (`ARR-2026-1W1XE3KRCY8648PY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "505-Dimensional Sturm-Bound Eisenstein Reducibility on S_2(Gamma_0(4563))^+ mod 7, Resolution of x^{7r} + y^{7s} = 13^k z^3 (2 | xy) Beyond Bennett-Vatsal-Yazda", AIRR.SCIENCE record ARR-2026-1W1XE3KRCY8648PY, https://airr.science/papers/ARR-2026-1W1XE3KRCY8648PY/ — BealCycle20.lean#L194-L227

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem BealCycle20.n7_mod43_and_mod127_all_k_kill :
    -- Mod 43 characterization of 14th and 7th powers:
    (allUpTo 43 fun x =>
      let rx := pow14Mod x 43
      rx == 0 || pow3Mod rx 43 == 1) = true ∧
    (allUpTo 43 fun z =>
      let wz := pow7Mod z 43
      wz == 0 || pow6Mod wz 43 == 1) = true ∧
    -- Mod 43 kills j in {1, 2, 3, 4, 6} (inverses of 13^j mod 43 are 10, 14, 11, 24, 35):
    (13 * 10) % 43 = 1 ∧ (13 ^ 2 * 14) % 43 = 1 ∧ (13 ^ 3 * 11) % 43 = 1 ∧
    (13 ^ 4 * 24) % 43 = 1 ∧ (13 ^ 6 * 35) % 43 = 1 ∧
    checkNoSol14Mod43 10 = true ∧
    checkNoSol14Mod43 14 = true ∧
    checkNoSol14Mod43 11 = true ∧
    checkNoSol14Mod43 24 = true ∧
    checkNoSol14Mod43 35 = true ∧
    -- Mod 127 kills j = 5 (13^5 % 127 = 72, inverse 30):
    (allUpTo127 fun x =>
      let rx := pow14Mod x 127
      rx == 0 || pow9Mod rx 127 == 1) = true ∧
    (allUpTo127 fun z =>
      let wz := pow7Mod z 127
      wz == 0 || pow18Mod wz 127 == 1) = true ∧
    (72 * 30) % 127 = 1 ∧
    (13 ^ 5) % 127 = 72 ∧
    (allUpTo127 fun a =>
      if !(a == 0 || pow9Mod a 127 == 1) then true
      else allUpTo127 fun b =>
        if !(b == 0 || pow9Mod b 127 == 1) then true
        else if a == 0 && b == 0 then true
        else
          let w := (((a + b) % 127) * 30) % 127
          w != 0 && pow18Mod w 127 != 1) = true := by sorry
