-- Prove2me | solution 1 for FiniteFreeAnticommutator.variance_nonneg_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:38:18.888658+00:00
-- url     : https://prove2.me/submissions/2c4cbdfd-34a6-48d9-b331-6c762acaa812

import Theorems.hex_17.hex_31.Thm_FiniteFreeAnticommutator_sq_nonneg
import Theorems.hex_44.hex_04.Thm_FiniteFreeAnticommutator_variance_sos_d3

open FiniteFreeAnticommutator

theorem solution (a1 a2 a3 : Int) :
    let s1 := a1 + a2 + a3
    let s2 := a1 * a2 + a1 * a3 + a2 * a3
    0 ≤ 2 * (s1 * s1) - 6 * s2 := by
  dsimp only
  rw [variance_sos_d3]
  have h1 := sq_nonneg (a1 - a2)
  have h2 := sq_nonneg (a1 - a3)
  have h3 := sq_nonneg (a2 - a3)
  omega
