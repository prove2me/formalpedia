-- Prove2me | solution 1 for StrassenSpectrumObstruction.mul_listSum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:41:48.153209+00:00
-- url     : https://prove2.me/submissions/3e5a68aa-7b92-4075-aff6-6541e8e02256

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution {S : Type} (R : StrassenSemiring S) (a : S) :
    ∀ (ys : List S), R.mul a (listSum R ys) = listSum R (ys.map (R.mul a))
  | [] => by
      simp only [listSum, List.map_nil]
      rw [R.mul_comm, R.zero_mul]
  | y :: ys => by
      simp only [listSum, List.map_cons]
      rw [R.left_distrib, solution R a ys]
