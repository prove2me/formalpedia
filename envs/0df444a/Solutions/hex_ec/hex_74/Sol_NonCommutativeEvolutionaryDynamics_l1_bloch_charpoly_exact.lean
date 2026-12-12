-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l1_bloch_charpoly_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:45:41.025953+00:00
-- url     : https://prove2.me/submissions/63307f10-a736-4041-af79-d9b0b7691e2d

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (s Om gp mu xi : Int) :
    detM1 s Om gp mu xi = P1 s Om gp mu xi := by
  dsimp [detM1, P1]
  have h1 : (-2 * Om) * (2 * Om) = -(4 * Om * Om) := by
    have hn : (-2 : Int) * 2 = -4 := by decide
    calc
      (-2 * Om) * (2 * Om) = ((-2) * 2) * (Om * Om) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = -(4 * Om * Om) := by rw [hn, Int.neg_mul]; simp only [Int.mul_assoc]
  have h2 : xi * ((xi + 2 * mu) * (xi + 2 * mu + gp) - (-2 * Om) * (2 * Om))
      = xi * (xi + 2 * mu) * (xi + 2 * mu + gp) + 4 * Om * Om * xi := by
    rw [h1, Int.sub_neg, Int.mul_add, ← Int.mul_assoc]
    have hcomm : xi * (4 * Om * Om) = 4 * Om * Om * xi := Int.mul_comm _ _
    rw [hcomm]
  have h3 : (-s) * ((-s) * (xi + 2 * mu + gp)) = s * s * (xi + 2 * mu + gp) := by
    rw [← Int.mul_assoc, Int.neg_mul_neg]
  rw [h2, h3]
