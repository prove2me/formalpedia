-- Prove2me | solution 1 for DenseClusteringDyadicV3.cert_ising_2x2_gap_benchmark
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:52:36.297365+00:00
-- url     : https://prove2.me/submissions/08443bd5-c2f2-4c90-9236-8ad8c3119bcd

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution :
    let S : Mat2 := ⟨4, -4, -4, 4⟩
    (Mat2.apply S 1 1 = (0, 0)) ∧
    (Mat2.mul S S = Mat2.smul 8 S) ∧
    (normSq2 (Mat2.apply S 1 0) = 32) := by
  decide
