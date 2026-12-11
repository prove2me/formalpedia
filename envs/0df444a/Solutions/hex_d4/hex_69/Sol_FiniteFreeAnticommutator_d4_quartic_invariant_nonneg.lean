-- Prove2me | solution 1 for FiniteFreeAnticommutator.d4_quartic_invariant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:43:43.099185+00:00
-- url     : https://prove2.me/submissions/0b48be35-7637-4fc3-9eb0-1294af333efc

import Theorems.hex_2e.hex_c7.Thm_FiniteFreeAnticommutator_d4_quartic_invariant_sos
import Theorems.hex_17.hex_31.Thm_FiniteFreeAnticommutator_sq_nonneg

open FiniteFreeAnticommutator

theorem solution (a1 a2 a3 a4 : Int) :
    let s1 := a1 + a2 + a3 + a4
    let s2 := a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4
    let s3 := a1 * a2 * a3 + a1 * a2 * a4 + a1 * a3 * a4 + a2 * a3 * a4
    let s4 := a1 * a2 * a3 * a4
    0 ≤ s2 * s2 - 3 * s1 * s3 + 12 * s4 := by
  dsimp only
  have h := d4_quartic_invariant_sos a1 a2 a3 a4
  dsimp only at h
  have h1 := sq_nonneg ((a1 - a2) * (a3 - a4))
  have h2 := sq_nonneg ((a1 - a3) * (a2 - a4))
  have h3 := sq_nonneg ((a1 - a4) * (a2 - a3))
  omega
