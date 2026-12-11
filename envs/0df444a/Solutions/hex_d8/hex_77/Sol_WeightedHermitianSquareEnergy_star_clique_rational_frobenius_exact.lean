-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.star_clique_rational_frobenius_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:53:25.473925+00:00
-- url     : https://prove2.me/submissions/55633c10-8f02-4e2e-9e21-69aafb895cf9

theorem solution (m : Int) :
    (m * m * m) * (m * m * m) * ((m * m + 1) * (m * m + 1)) + 2 * (m * m * m * m) * (m * m + 1) =
      2 * (m * m * m * m) * ((m * m + 1) * (m * m + 1)) + (m * m * m * m) * (m * m * m * m - 1) * (m * m) := by
  let M2 : Int := m * m
  let M4 : Int := M2 * M2
  have h1 : m * m * m * (m * m * m) = M4 * M2 := by
    dsimp only [M4, M2]
    calc m * m * m * (m * m * m) = m * m * m * m * m * m := by
          rw [← Int.mul_assoc (m * m * m) (m * m) m, ← Int.mul_assoc (m * m * m) m m]
      _ = (m * m * (m * m)) * (m * m) := by
          rw [← Int.mul_assoc (m * m) m m, ← Int.mul_assoc (m * m * m * m) m m]
  have h2 : m * m * m * m = M4 := by
    dsimp only [M4, M2]; exact Int.mul_assoc (m * m) m m
  rw [h1, h2]
  change M4 * M2 * ((M2 + 1) * (M2 + 1)) + 2 * M4 * (M2 + 1) =
    2 * M4 * ((M2 + 1) * (M2 + 1)) + M4 * (M4 - 1) * M2
  have hsq : (M2 + 1) * (M2 + 1) = M4 + 2 * M2 + 1 := by
    dsimp only [M4]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  rw [hsq]
  have lhs_e : M4 * M2 * (M4 + 2 * M2 + 1) + 2 * M4 * (M2 + 1) =
      M4 * M4 * M2 + 2 * (M4 * M4) + 3 * (M4 * M2) + 2 * M4 := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]
    have ca : M4 * M2 * M4 = M4 * M4 * M2 := by
      rw [Int.mul_assoc M4 M2 M4, Int.mul_comm M2 M4, ← Int.mul_assoc M4 M4 M2]
    have cb : M4 * M2 * (2 * M2) = 2 * (M4 * M4) := by
      dsimp only [M4]
      calc (M2 * M2) * M2 * (2 * M2) = 2 * ((M2 * M2) * M2 * M2) := by
            rw [Int.mul_comm ((M2 * M2) * M2) (2 * M2), Int.mul_assoc 2 M2 _, Int.mul_comm M2 _]
        _ = 2 * ((M2 * M2) * (M2 * M2)) := by rw [Int.mul_assoc (M2 * M2) M2 M2]
    have cc : 2 * M4 * M2 = 2 * (M4 * M2) := Int.mul_assoc 2 M4 M2
    omega
  have rhs_e : 2 * M4 * (M4 + 2 * M2 + 1) + M4 * (M4 - 1) * M2 =
      M4 * M4 * M2 + 2 * (M4 * M4) + 3 * (M4 * M2) + 2 * M4 := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_sub, Int.mul_one, Int.sub_mul]
    have ca : 2 * M4 * M4 = 2 * (M4 * M4) := Int.mul_assoc 2 M4 M4
    have cb : 2 * M4 * (2 * M2) = 4 * (M4 * M2) := by
      calc 2 * M4 * (2 * M2) = 2 * (2 * (M4 * M2)) := by
            rw [Int.mul_assoc 2 M4 (2 * M2), Int.mul_comm M4 (2 * M2), Int.mul_assoc 2 M2 M4, Int.mul_comm M2 M4]
        _ = 4 * (M4 * M2) := by omega
    omega
  omega
