-- Prove2me | solution 1 for QuditBH.rot50_order_three
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:19.058789+00:00
-- url     : https://prove2.me/submissions/d34e22f2-2c0b-4c4f-a523-e77808f2e5fb

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution :
    ∀ i j : Fin 3,
      matMul3 (matMul3 rot50 rot50) rot50 i.val j.val =
        if i.val = j.val then 125000 else 0 := by
  decide +kernel
