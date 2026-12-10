-- Prove2me | solution 2 for FermionicKyFanMultigraph.cubic_sign_at_core_Q
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:43:38.271717+00:00
-- url     : https://prove2.me/submissions/40824fa7-2e97-43b0-9e6e-8bc3cdb490bc

import Mathlib.Tactic

theorem solution (r a : Int) :
    let z := r * (r * a + r - 1)
    8 * z * z * z
    - 8 * (a * r * r + r * r - 2 * r) * z * z
    + (6 * r * r * r * r - 12 * r * r * r + 6 * r * r - 8 * a * r * r * r * r - 8 * a * r * r * r) * z
    + 2 * (5 * a * r * r * r * r * r * r - 6 * a * r * r * r * r * r + a * r * r * r * r
           - 4 * r * r * r * r * r * r + 7 * r * r * r * r * r - 2 * r * r * r * r - r * r * r)
    = - 2 * (r * r * r * r) * (2 * a * r - r + 1) * (2 * a * r - r + 1) := by
  intro z
  simp only [z]
  ring
