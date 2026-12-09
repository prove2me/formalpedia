-- Prove2me | solution 1 for NDLEnergy.pairDiffSq_closed_aux
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:57:39.20019+00:00
-- url     : https://prove2.me/submissions/69545dd0-3438-4761-b32f-3c3171a6edb6

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM
import Theorems.hex_83.hex_71.Thm_NDLEnergy_pairDiffSqRow_closed

open NDLEnergy

theorem solution (xs ys : List Int) :
    pairDiffSq xs ys =
      (ys.length : Int) * sumSqInt xs - 2 * sumInt xs * sumInt ys + (xs.length : Int) * sumSqInt ys := by
  induction xs with
  | nil =>
    dsimp [pairDiffSq, sumInt, sumSqInt, List.length]
    omega
  | cons x xs ih =>
    dsimp [pairDiffSq, sumInt, sumSqInt, List.length]
    rw [pairDiffSqRow_closed, ih]
    have hmul :
        (ys.length : Int) * (x * x) - 2 * x * sumInt ys + sumSqInt ys +
          ((ys.length : Int) * sumSqInt xs - 2 * sumInt xs * sumInt ys + (xs.length : Int) * sumSqInt ys)
        = (ys.length : Int) * (x * x + sumSqInt xs) - 2 * (x + sumInt xs) * sumInt ys +
          ((xs.length : Int) + 1) * sumSqInt ys := by
      have e1 : (ys.length : Int) * (x * x + sumSqInt xs) =
          (ys.length : Int) * (x * x) + (ys.length : Int) * sumSqInt xs := Int.mul_add _ _ _
      have e2 : 2 * (x + sumInt xs) * sumInt ys =
          2 * x * sumInt ys + 2 * sumInt xs * sumInt ys := by
        rw [Int.mul_add, Int.add_mul]
      have e3 : ((xs.length : Int) + 1) * sumSqInt ys =
          (xs.length : Int) * sumSqInt ys + sumSqInt ys := by
        rw [Int.add_mul, Int.one_mul]
      omega
    exact hmul
