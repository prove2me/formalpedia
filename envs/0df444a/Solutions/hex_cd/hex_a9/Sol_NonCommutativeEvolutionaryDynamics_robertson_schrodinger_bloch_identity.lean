-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.robertson_schrodinger_bloch_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:44:33.683148+00:00
-- url     : https://prove2.me/submissions/d9b88030-55f8-46cb-942b-3d0482a706ce

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (s Om x y z : Int) :
    blochVarF4 s z * blochVarH4 Om x
      - blochCovFH2 s Om x z * blochCovFH2 s Om x z
      - blochCommHF2 s Om y * blochCommHF2 s Om y
    = 4 * s * s * Om * Om * (1 - x * x - y * y - z * z) := by
  dsimp [blochVarF4, blochVarH4, blochCovFH2, blochCommHF2]
  have hmul : (1 - z * z) * (1 - x * x) = 1 - x * x - z * z + x * x * z * z := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    simp only [Int.mul_one, Int.mul_comm, Int.mul_left_comm]
    omega
  have h1 : (s * s * (1 - z * z)) * (4 * Om * Om * (1 - x * x))
      = (4 * s * s * Om * Om) * (1 - x * x - z * z + x * x * z * z) := by
    calc
      (s * s * (1 - z * z)) * (4 * Om * Om * (1 - x * x))
        = (4 * s * s * Om * Om) * ((1 - z * z) * (1 - x * x)) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (4 * s * s * Om * Om) * (1 - x * x - z * z + x * x * z * z) := by rw [hmul]
  have h2 : (-2 * s * Om * x * z) * (-2 * s * Om * x * z)
      = (4 * s * s * Om * Om) * (x * x * z * z) := by
    have hn : (-2 : Int) * (-2) = 4 := by decide
    calc
      (-2 * s * Om * x * z) * (-2 * s * Om * x * z)
        = ((-2) * (-2)) * (s * s * Om * Om * (x * x * z * z)) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (4 * s * s * Om * Om) * (x * x * z * z) := by
            rw [hn]; simp only [Int.mul_assoc]
  have h3 : (2 * s * Om * y) * (2 * s * Om * y)
      = (4 * s * s * Om * Om) * (y * y) := by
    have hn : (2 : Int) * 2 = 4 := by decide
    calc
      (2 * s * Om * y) * (2 * s * Om * y)
        = (2 * 2) * (s * s * Om * Om * (y * y)) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (4 * s * s * Om * Om) * (y * y) := by
            rw [hn]; simp only [Int.mul_assoc]
  rw [h1, h2, h3, ← Int.mul_sub, ← Int.mul_sub]
  congr 1
  omega
