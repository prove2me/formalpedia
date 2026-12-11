-- Prove2me | solution 1 for QuantumWassersteinQEC.hamming_ball_ame43_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:49:57.04012+00:00
-- url     : https://prove2.me/submissions/54ccbb16-6e4f-418b-bde5-de0130ca3843

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution :
    let d4 : Nat := 3 ^ 4
    let b0 : Nat := 1
    let b1 : Nat := 1 + 4 * (3 ^ 2 - 1)
    let b2 : Nat := 1 + 4 * (3 ^ 2 - 1) + 6 * (3 ^ 2 - 1) ^ 2
    b0 = 1 ∧ b1 = 33 ∧ d4 ≤ b2 ∧ (d4 - b0) + (d4 - b1) = 128 ∧ d4 = 81 := by
  decide
