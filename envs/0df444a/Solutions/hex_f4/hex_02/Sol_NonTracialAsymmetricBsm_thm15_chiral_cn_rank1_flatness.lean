-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm15_chiral_cn_rank1_flatness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:22:03.584996+00:00
-- url     : https://prove2.me/submissions/4c6e9d7d-856a-4426-b068-c2ea32210e75

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (n D u : Int) (hn : 5 ≤ n) (hu : 0 < u) (hq : u < D) :
    let q := D - u
    -- Cleared by n*D: M has diag (q, u), off-diag^2 = u*q
    q + u = D ∧ 0 < D ∧ q * u - u * q = 0 ∧ 0 < n := by
  refine ⟨by omega, by omega, by grind, by omega⟩
