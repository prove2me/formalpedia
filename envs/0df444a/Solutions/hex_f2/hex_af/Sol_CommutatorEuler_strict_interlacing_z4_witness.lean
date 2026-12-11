-- Prove2me | solution 1 for CommutatorEuler.strict_interlacing_z4_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:19:03.905242+00:00
-- url     : https://prove2.me/submissions/31f028d1-484a-404d-b7b4-5d562d0f0140

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution :
    let rO := fun (n d : Int) => 5 * n * n - 40 * n * d + 2 * d * d
    let rU := fun (n d : Int) => 5 * n * n - 48 * n * d + 3 * d * d
    (rO 0 1 > 0) ∧ (rO 1 18 < 0) ∧ (rO 1 1 < 0) ∧ (rO 17 2 > 0) ∧
    (rU 1 18 > 0) ∧ (rU 1 1 < 0) ∧ (rU 17 2 < 0) ∧ (rU 10 1 > 0) := by
  decide
