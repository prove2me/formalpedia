-- Prove2me | solution 1 for BealCycle20.mod8_n2_and_phi7_nondiv_13
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:10:24.513774+00:00
-- url     : https://prove2.me/submissions/dccdfd9e-10db-4457-a46e-aacca29b212e

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem solution :
    (allUpTo 8 fun x => allUpTo 8 fun y => allUpTo 8 fun z =>
      if x % 2 == 0 && y % 2 == 0 then true
      else ((x ^ 14 + y ^ 14) % 8 != (5 * z * z) % 8)) = true ∧
    (allUpTo 13 fun a => allUpTo 13 fun b =>
      if a == 0 && b == 0 then true
      else (phi7Mod13 a b != 0)) = true := by
  decide
