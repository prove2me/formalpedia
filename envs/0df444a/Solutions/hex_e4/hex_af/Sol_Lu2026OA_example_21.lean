-- Prove2me | solution 1 for Lu2026OA.example_21
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:44:43.773657+00:00
-- url     : https://prove2.me/submissions/ecf38e96-474e-4e7f-ada0-d9dec19934ee

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
open Lu2026OA

theorem solution :
    IsDiffMatrix 4 (fun (i : Fin 4) (j : Fin 21) =>
        ((![![2, 5, 8, 19, 13, 16, 3, 6, 9, 18, 12, 15, 1, 11, 14, 20, 7, 10, 0, 4, 17],
            ![19, 16, 13, 2, 8, 5, 18, 15, 12, 3, 9, 6, 20, 10, 7, 1, 14, 11, 0, 17, 4],
            ![1, 11, 0, 20, 0, 10, 6, 16, 5, 15, 16, 5, 3, 20, 9, 18, 12, 1, 0, 11, 10],
            ![11, 6, 4, 4, 11, 6, 18, 13, 11, 18, 4, 20, 4, 6, 11, 11, 11, 20, 8, 3, 10]] i j : ℕ) :
          ZMod 21)) ∧
    IsAdder (fun (i : Fin 4) (j : Fin 21) =>
        ((![![2, 5, 8, 19, 13, 16, 3, 6, 9, 18, 12, 15, 1, 11, 14, 20, 7, 10, 0, 4, 17],
            ![19, 16, 13, 2, 8, 5, 18, 15, 12, 3, 9, 6, 20, 10, 7, 1, 14, 11, 0, 17, 4],
            ![1, 11, 0, 20, 0, 10, 6, 16, 5, 15, 16, 5, 3, 20, 9, 18, 12, 1, 0, 11, 10],
            ![11, 6, 4, 4, 11, 6, 18, 13, 11, 18, 4, 20, 4, 6, 11, 11, 11, 20, 8, 3, 10]] i j : ℕ) :
          ZMod 21))
      (fun j => ((![16, 4, 10, 11, 17, 5, 18, 6, 12, 9, 15, 3, 7, 2, 1, 20, 19, 14, 13, 0, 8] j : ℕ) :
        ZMod 21)) := by
  unfold IsAdder withAdder
  unfold IsDiffMatrix
  set_option maxRecDepth 100000 in
  decide +kernel


