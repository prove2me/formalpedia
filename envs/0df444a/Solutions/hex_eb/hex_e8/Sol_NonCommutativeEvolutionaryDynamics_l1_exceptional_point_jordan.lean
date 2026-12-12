-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l1_exceptional_point_jordan
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:45:57.868135+00:00
-- url     : https://prove2.me/submissions/fd9c610a-cce1-4887-8504-0802533e17d0

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (Om xi : Int) :
    P1 (2 * Om) Om 0 0 xi = xi * xi * xi := by
  dsimp [P1]
  have hmul : (2 * Om) * (2 * Om) = 4 * Om * Om := by
    have hn : (2 : Int) * 2 = 4 := by decide
    calc
      (2 * Om) * (2 * Om) = (2 * 2) * (Om * Om) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 4 * Om * Om := by rw [hn]; simp only [Int.mul_assoc]
  simp only [Int.add_zero, hmul]
  omega
