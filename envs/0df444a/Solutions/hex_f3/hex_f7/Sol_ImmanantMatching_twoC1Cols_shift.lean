-- Prove2me | solution 1 for ImmanantMatching.twoC1Cols_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:56:50.782984+00:00
-- url     : https://prove2.me/submissions/b8eb4c12-18d6-432d-8a1c-41f57946730c

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (j d : Nat) : ∀ cols : List Nat,
    twoC1Cols (j + d) cols = twoC1Cols j cols + 2 * (d : Int) * (sumCols cols : Int)
  | [] => by simp [twoC1Cols, sumCols]
  | c :: rest => by
    have ih := solution (j + 1) d rest
    have hidx : j + d + 1 = j + 1 + d := by omega
    simp [twoC1Cols, sumCols, hidx, ih]
    grind
