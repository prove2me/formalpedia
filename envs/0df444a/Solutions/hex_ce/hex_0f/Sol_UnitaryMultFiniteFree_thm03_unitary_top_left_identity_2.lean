-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm03_unitary_top_left_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:14:34.868411+00:00
-- url     : https://prove2.me/submissions/8b68fe3e-08a5-4e9c-b8f1-821af3bbcbaa

theorem solution (n D2 A B : Int) :
    n * ((D2 * D2 - A * B) - B * (D2 - A) - A * (D2 - B))
    = n * ((D2 - A) * (D2 - B)) := by
  have h : (D2 * D2 - A * B) - B * (D2 - A) - A * (D2 - B) = (D2 - A) * (D2 - B) := by
    have h1 : B * (D2 - A) = B * D2 - B * A := Int.mul_sub B D2 A
    have h2 : A * (D2 - B) = A * D2 - A * B := Int.mul_sub A D2 B
    have h3 : (D2 - A) * (D2 - B) = D2 * D2 - D2 * B - (A * D2 - A * B) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h4 : B * A = A * B := Int.mul_comm B A
    have h5 : B * D2 = D2 * B := Int.mul_comm B D2
    rw [h1, h2, h3, h4, h5]
    omega
  rw [h]
