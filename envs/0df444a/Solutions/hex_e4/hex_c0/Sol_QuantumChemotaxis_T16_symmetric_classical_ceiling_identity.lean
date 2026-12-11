-- Prove2me | solution 1 for QuantumChemotaxis.T16_symmetric_classical_ceiling_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:01:59.824874+00:00
-- url     : https://prove2.me/submissions/277d5da5-c197-41d6-bdc0-517377a061ee

theorem solution (u : Int) :
    4 * (((1 + u) * (1 + u)) * (((1 + u) * (1 + u)) * ((1 + u) * (1 + u)))) -
    27 * ((u * (u + 2)) * (u * (u + 2))) =
    ((u * u + 2 * u - 2) * (u * u + 2 * u - 2)) * (4 * (u * u) + 8 * u + 1) := by
  let s : Int := u * u + 2 * u
  have hs1 : (1 + u) * (1 + u) = s + 1 := by
    simp only [s, Int.add_mul, Int.mul_add]
    omega
  have hs2 : u * (u + 2) = s := by
    simp only [s, Int.mul_add]
    have e : u * 2 = 2 * u := Int.mul_comm u 2
    omega
  have hrhs1 : 4 * (u * u) + 8 * u + 1 = 4 * s + 1 := by
    simp only [s]; omega
  rw [hs1, hs2, hrhs1]
  change 4 * ((s + 1) * ((s + 1) * (s + 1))) - 27 * (s * s) = (s - 2) * (s - 2) * (4 * s + 1)
  have eL : 4 * ((s + 1) * ((s + 1) * (s + 1))) - 27 * (s * s) =
            4 * (s * (s * s)) - 15 * (s * s) + 12 * s + 4 := by
    have cub : (s + 1) * ((s + 1) * (s + 1)) = s * (s * s) + 3 * (s * s) + 3 * s + 1 := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    rw [cub]
    omega
  have eR : (s - 2) * (s - 2) * (4 * s + 1) =
            4 * (s * (s * s)) - 15 * (s * s) + 12 * s + 4 := by
    have sq1 : (s - 2) * (s - 2) = s * s - 4 * s + 4 := by
      simp only [Int.sub_mul, Int.mul_sub]
      have c1 : s * 2 = 2 * s := Int.mul_comm s 2
      omega
    rw [sq1]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_one]
    have m1 : s * s * (4 * s) = 4 * (s * (s * s)) := by
      rw [Int.mul_comm (s * s) (4 * s), Int.mul_assoc]
    have m2 : 4 * s * (4 * s) = 16 * (s * s) := by
      rw [Int.mul_assoc, ← Int.mul_assoc s 4 s, Int.mul_comm s 4, Int.mul_assoc 4 s s, ← Int.mul_assoc 4 4]
      rfl
    have m3 : 4 * (4 * s) = 16 * s := by omega
    rw [m1, m2, m3]
    omega
  rw [eL, eR]
