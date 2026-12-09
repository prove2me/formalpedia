-- Prove2me | solution 1 for YM210.zero_add_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:34:15.605463+00:00
-- url     : https://prove2.me/submissions/061728ff-7464-4cf4-8700-e01f175a9186

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ

open YM210

theorem solution : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (solution n)
