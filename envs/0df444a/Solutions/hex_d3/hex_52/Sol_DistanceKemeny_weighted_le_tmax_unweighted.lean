-- Prove2me | solution 1 for DistanceKemeny.weighted_le_tmax_unweighted
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:10:44.020738+00:00
-- url     : https://prove2.me/submissions/5fcee900-d35d-4118-acc8-397239a89918

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny
theorem solution (c tmax : Int) (xs : List (Int × Int))
    (hbnd : ∀ p ∈ xs, p.1 ≤ tmax) :
    sumTShift2 c xs ≤ tmax * sumShift2 c xs := by
  induction xs with
  | nil => simp [sumTShift2, sumShift2]
  | cons p rest ih =>
    obtain ⟨t, y⟩ := p
    simp only [sumTShift2, sumShift2]
    have hs : 0 ≤ (y - c) * (y - c) := by
      rcases Int.le_total 0 (y - c) with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    have h1 : t * ((y - c) * (y - c)) ≤ tmax * ((y - c) * (y - c)) :=
      Int.mul_le_mul_of_nonneg_right (hbnd (t, y) (by simp)) hs
    have h2 := ih (fun q hq => hbnd q (by simp [hq]))
    rw [Int.mul_add]; omega
#print axioms solution
