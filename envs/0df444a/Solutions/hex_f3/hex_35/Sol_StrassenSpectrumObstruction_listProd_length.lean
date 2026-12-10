-- Prove2me | solution 1 for StrassenSpectrumObstruction.listProd_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:41:59.653035+00:00
-- url     : https://prove2.me/submissions/af753df9-4db7-47ec-aa6f-8c2ee5053e9f

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution {S : Type} (R : StrassenSemiring S) :
    ∀ (xs ys : List S), (listProd R xs ys).length = xs.length * ys.length
  | [], ys => by simp [listProd]
  | x :: xs, ys => by
      simp only [listProd, List.length_append, List.length_map, List.length_cons]
      rw [solution R xs ys, Nat.succ_mul, Nat.add_comm]
