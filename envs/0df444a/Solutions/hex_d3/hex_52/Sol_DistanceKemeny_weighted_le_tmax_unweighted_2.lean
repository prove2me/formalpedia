-- Prove2me | solution 2 for DistanceKemeny.weighted_le_tmax_unweighted
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:11:11.628396+00:00
-- url     : https://prove2.me/submissions/0f54213c-c79d-412d-9905-ad10f584c906

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX
import Theorems.hex_9c.hex_7b.Thm_DistanceKemeny_sq_nonneg_int

open DistanceKemeny

theorem solution (c tmax : Int) (xs : List (Int × Int))
    (hbnd : ∀ p ∈ xs, p.1 ≤ tmax) :
    sumTShift2 c xs ≤ tmax * sumShift2 c xs := by
  induction xs with
  | nil =>
    dsimp [sumTShift2, sumShift2]
    omega
  | cons p rest ih =>
    rcases p with ⟨t, y⟩
    dsimp [sumTShift2, sumShift2]
    have ht : t ≤ tmax := hbnd (t, y) (List.mem_cons_self ..)
    have hrest : sumTShift2 c rest ≤ tmax * sumShift2 c rest :=
      ih (fun q hq => hbnd q (List.mem_cons_of_mem _ hq))
    have hsq : 0 ≤ (y - c) * (y - c) := sq_nonneg_int (y - c)
    have hpt : t * ((y - c) * (y - c)) ≤ tmax * ((y - c) * (y - c)) := by
      have hd : 0 ≤ (tmax - t) * ((y - c) * (y - c)) := Int.mul_nonneg (by omega) hsq
      rw [Int.sub_mul] at hd
      omega
    rw [Int.mul_add]
    omega
