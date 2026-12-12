-- Prove2me | solution 2 for QuditBH.rot50_order_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:06:37.179343+00:00
-- url     : https://prove2.me/submissions/ad6d65cc-72c6-4066-a26f-4be23e5e6f00

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution :
    ∀ i j : Fin 3,
      matMul3 (matMul3 rot50 rot50) rot50 i.val j.val =
        if i.val = j.val then 125000 else 0 := by
  decide
