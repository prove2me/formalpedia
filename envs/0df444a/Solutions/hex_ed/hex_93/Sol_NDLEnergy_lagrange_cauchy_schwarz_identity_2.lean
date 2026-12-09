-- Prove2me | solution 2 for NDLEnergy.lagrange_cauchy_schwarz_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:02:42.557571+00:00
-- url     : https://prove2.me/submissions/1d71895d-7437-426d-b8c7-66afd24504c4

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM
import Theorems.hex_f5.hex_c7.Thm_NDLEnergy_pairDiffSq_closed_aux
import Theorems.hex_0b.hex_9d.Thm_NDLEnergy_pairDiffSq_nonneg

open NDLEnergy

theorem solution (xs : List Int) :
    2 * ((xs.length : Int) * sumSqInt xs - sumInt xs * sumInt xs) = pairDiffSq xs xs ∧
      sumInt xs * sumInt xs ≤ (xs.length : Int) * sumSqInt xs := by
  have hclosed := pairDiffSq_closed_aux xs xs
  have hid : 2 * ((xs.length : Int) * sumSqInt xs - sumInt xs * sumInt xs) = pairDiffSq xs xs := by
    rw [hclosed]
    have e1 : 2 * ((xs.length : Int) * sumSqInt xs - sumInt xs * sumInt xs) =
        2 * ((xs.length : Int) * sumSqInt xs) - 2 * (sumInt xs * sumInt xs) := Int.mul_sub _ _ _
    have e2 : 2 * (sumInt xs * sumInt xs) = 2 * sumInt xs * sumInt xs := (Int.mul_assoc 2 _ _).symm
    omega
  constructor
  · exact hid
  · have hnn := pairDiffSq_nonneg xs xs
    omega
