-- Prove2me | solution 2 for CovariantQECGeometry.horodecki_average_fidelity_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:58:51.757121+00:00
-- url     : https://prove2.me/submissions/eaf64941-de9d-4bec-ada7-2c9d949b78cd

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (K p q : Int) (hK : 1 ≤ K) (hpq : p ≤ q) :
    (K + 1) * q - (K * p + q) = K * (q - p)
    ∧ (K + 1) * p ≤ K * p + q
    ∧ ((K + 1) * p = K * p + q ↔ p = q)
    ∧ 0 < K + 1 := by
  have hexp : (K + 1) * p = K * p + p := by grind
  refine ⟨by grind, ?_, ?_, by omega⟩
  · omega
  · constructor <;> intro h <;> omega
