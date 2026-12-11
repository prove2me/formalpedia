-- Prove2me | solution 2 for QuantumEcology.T34_hadamard_gram_optimality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:21:15.103276+00:00
-- url     : https://prove2.me/submissions/b8297563-f523-495b-82b5-cb336c52f761

import Theorems.hex_53.hex_8c.Thm_QuantumEcology_sq_nonneg

open QuantumEcology

theorem solution (N p : Int) :
    N * N - p * p ≤ N * N := by
  have hp : p * p ≥ 0 := sq_nonneg p
  omega
