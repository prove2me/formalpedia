-- Prove2me | solution 2 for QuantumEnzymeCatalysis.T25_bursting_threshold_drive_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:05:35.364694+00:00
-- url     : https://prove2.me/submissions/278ae8c1-1ac7-462f-a76f-2308eca651e3

theorem solution (A d y1 y2 : Int) (hA : 1 ≤ A) (hy : y1 < y2) :
    A * (A * A + A * y1 + d * d) < A * (A * A + A * y2 + d * d) := by
  have h1 : A * y1 < A * y2 := by
    have hp : 0 < A * (y2 - y1) := Int.mul_pos (by omega) (by omega)
    rw [Int.mul_sub] at hp; omega
  have hp2 : 0 < A * ((A * A + A * y2 + d * d) - (A * A + A * y1 + d * d)) :=
    Int.mul_pos (by omega) (by omega)
  rw [Int.mul_sub] at hp2; omega
