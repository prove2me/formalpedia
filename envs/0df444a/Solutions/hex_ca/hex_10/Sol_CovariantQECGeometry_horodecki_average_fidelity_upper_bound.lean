-- Prove2me | solution 1 for CovariantQECGeometry.horodecki_average_fidelity_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:57:55.573694+00:00
-- url     : https://prove2.me/submissions/7041f73b-12c0-4f8f-bf73-9d0f4d1e43f6

import Mathlib
import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (K p q : Int) (hK : 1 ≤ K) (hpq : p ≤ q) :
    (K + 1) * q - (K * p + q) = K * (q - p)
    ∧ (K + 1) * p ≤ K * p + q
    ∧ ((K + 1) * p = K * p + q ↔ p = q)
    ∧ 0 < K + 1 := by
  refine ⟨by ring, by linarith, ?_, by linarith⟩
  constructor <;> intro h <;> linarith
