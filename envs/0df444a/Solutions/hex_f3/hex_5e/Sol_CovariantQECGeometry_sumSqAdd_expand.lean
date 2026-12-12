-- Prove2me | solution 1 for CovariantQECGeometry.sumSqAdd_expand
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:52:15.547377+00:00
-- url     : https://prove2.me/submissions/c597ea50-66ff-4bd5-940c-5c047495720c

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution :
    ∀ xs : List (Int × Int), sumSqAdd xs = sumSqFst xs + sumSqSnd xs + 2 * sumProd xs
  | [] => by simp [sumSqAdd, sumSqFst, sumSqSnd, sumProd]
  | (a, b) :: xs => by
      have ih := solution xs
      simp [sumSqAdd, sumSqFst, sumSqSnd, sumProd]
      grind
