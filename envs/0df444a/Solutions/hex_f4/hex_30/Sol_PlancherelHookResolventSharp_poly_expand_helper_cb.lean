-- Prove2me | solution 1 for PlancherelHookResolventSharp.poly_expand_helper_cb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:12:56.413417+00:00
-- url     : https://prove2.me/submissions/68691352-aa85-49d2-9654-f9dbcac9024e

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (x : Int) : x ^ 3 = x * x * x := by
  simp [Int.pow_succ, Int.pow_zero]
