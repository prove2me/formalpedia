-- Prove2me | solution 1 for PlancherelHookResolventSharp.int_pow3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:10:13.99268+00:00
-- url     : https://prove2.me/submissions/0ce3e73f-a988-4bc3-852e-7f0b4dd7f033

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (x : Int) : x ^ 3 = x * x * x := by simp [Int.pow_succ, Int.pow_zero]
