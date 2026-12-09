-- Prove2me | solution 1 for OpenAISunflowersSharpExt.vXor_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:05:29.179313+00:00
-- url     : https://prove2.me/submissions/2124f2c8-2058-4a08-b3ba-170eedcf7244

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_7b.hex_78.Thm_OpenAISunflowersSharpExt_bool_xor_false

open OpenAISunflowersSharpExt

theorem solution {b : Nat} (u : Vec2 b) : vXor u vZero = u := by
  funext i; exact bool_xor_false (u i)
