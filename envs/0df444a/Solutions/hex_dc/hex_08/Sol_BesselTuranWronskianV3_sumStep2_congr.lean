-- Prove2me | solution 1 for BesselTuranWronskianV3.sumStep2_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:15:58.18877+00:00
-- url     : https://prove2.me/submissions/04fe6384-ee38-4a11-8887-0339237b14de

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (k0 count : Nat) (f g : Nat -> Int)
    (h : ∀ j, j < count -> f (k0 + 2 * j) = g (k0 + 2 * j)) :
    sumStep2 k0 count f = sumStep2 k0 count g := by
  induction count with
  | zero => rfl
  | succ c ih =>
    simp only [sumStep2]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h c (Nat.lt_succ_self c)]
