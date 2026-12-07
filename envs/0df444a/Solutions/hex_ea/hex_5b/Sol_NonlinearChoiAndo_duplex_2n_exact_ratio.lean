-- Prove2me | solution 1 for NonlinearChoiAndo.duplex_2n_exact_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:21:10.055235+00:00
-- url     : https://prove2.me/submissions/86a54a1c-59bb-4a86-86b7-4c9dc3f978c1

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution (n e : Int) :
    let m := n - 1
    let x := e * e
    (2 * m * m * x - 2 * m * (x * x)) * (2 + x) =
      (m - x) * (2 * m * (2 * x + x * x)) := by
  dsimp only
  have h1 : 2 * (n - 1) * (n - 1) * (e * e) - 2 * (n - 1) * ((e * e) * (e * e)) =
      2 * (n - 1) * (e * e) * ((n - 1) - (e * e)) := by
    have a1 : 2 * (n - 1) * (e * e) * (n - 1) = 2 * (n - 1) * (n - 1) * (e * e) := by
      rw [Int.mul_assoc (2 * (n - 1)) (e * e) (n - 1), Int.mul_comm (e * e) (n - 1), ← Int.mul_assoc]
    have a2 : 2 * (n - 1) * (e * e) * (e * e) = 2 * (n - 1) * ((e * e) * (e * e)) :=
      Int.mul_assoc (2 * (n - 1)) (e * e) (e * e)
    rw [Int.mul_sub (2 * (n - 1) * (e * e)) (n - 1) (e * e), a1, a2]
  have h2 : 2 * (n - 1) * (2 * (e * e) + (e * e) * (e * e)) =
      2 * (n - 1) * (e * e) * (2 + (e * e)) := by
    have a1 : 2 * (n - 1) * (2 * (e * e)) = 2 * (n - 1) * (e * e) * 2 := by
      rw [Int.mul_comm 2 (e * e), ← Int.mul_assoc]
    have a2 : 2 * (n - 1) * ((e * e) * (e * e)) = 2 * (n - 1) * (e * e) * (e * e) :=
      (Int.mul_assoc (2 * (n - 1)) (e * e) (e * e)).symm
    rw [Int.mul_add (2 * (n - 1)) (2 * (e * e)) ((e * e) * (e * e)),
        Int.mul_add (2 * (n - 1) * (e * e)) 2 (e * e), a1, a2]
  rw [h1, h2]
  calc 2 * (n - 1) * (e * e) * (n - 1 - e * e) * (2 + e * e)
      = 2 * (n - 1) * (e * e) * ((n - 1 - e * e) * (2 + e * e)) := Int.mul_assoc _ _ _
    _ = 2 * (n - 1) * (e * e) * ((2 + e * e) * (n - 1 - e * e)) := by rw [Int.mul_comm (n - 1 - e * e) (2 + e * e)]
    _ = 2 * (n - 1) * (e * e) * (2 + e * e) * (n - 1 - e * e) := (Int.mul_assoc _ _ _).symm
    _ = (n - 1 - e * e) * (2 * (n - 1) * (e * e) * (2 + e * e)) := Int.mul_comm _ _
