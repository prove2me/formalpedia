-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T34_unbinding_monotonicity_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:07:54.390721+00:00
-- url     : https://prove2.me/submissions/03b7204b-cf38-4d50-81a4-745026867925

theorem solution (A Q y s k N0 : Int)
    (hA : 1 ≤ A) (hQ : 1 ≤ Q) (hy : 1 ≤ y) (hs : 1 ≤ s) (hk : 0 ≤ k) (hN0 : 0 ≤ N0) (hB : N0 ≤ 2 * (A * Q)) :
    0 < 2 * (s * (Q * N0)) + k * ((2 * Q + A * y) * N0) + (A * y) * (2 * (A * Q) - N0) +
        4 * (Q * (A * (Q + A * y))) := by
  have p1 : 0 ≤ 2 * (s * (Q * N0)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hN0))
  have p2 : 0 ≤ A * y := Int.mul_nonneg (by omega) (by omega)
  have p3 : 0 ≤ k * ((2 * Q + A * y) * N0) := Int.mul_nonneg hk (Int.mul_nonneg (by omega) hN0)
  have p4 : 0 ≤ (A * y) * (2 * (A * Q) - N0) := Int.mul_nonneg p2 (by omega)
  have p5 : 0 < 4 * (Q * (A * (Q + A * y))) :=
    Int.mul_pos (by omega) (Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega)))
  omega
