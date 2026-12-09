-- Prove2me | solution 1 for OpenAISunflowersSharpExt.mul_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:02:05.505971+00:00
-- url     : https://prove2.me/submissions/9dcd0886-990e-4f4c-9160-3ab4cd89e766

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (a b : Int) : (a * b) * (a * b) = (a * a) * (b * b) := by
  rw [Int.mul_assoc a b (a * b), ← Int.mul_assoc b a b, Int.mul_comm b a,
      Int.mul_assoc a b b, ← Int.mul_assoc a a (b * b)]
