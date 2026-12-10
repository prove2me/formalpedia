-- Prove2me | solution 1 for HypergraphSreChasm.gl6_orbit_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:51:13.337428+00:00
-- url     : https://prove2.me/submissions/1c6504f5-81b7-42d9-89c0-2a721fe31d32

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution :
    let gl6 : Nat := 63 * 62 * 60 * 56 * 48 * 32
    gl6 = 20158709760 ∧
    (1 + 1395 + 54684 + 357120 + 166656 + 468720 : Nat) = 2 ^ 20 ∧
    gl6 % 1 = 0 ∧ gl6 % 1395 = 0 ∧ gl6 % 54684 = 0 ∧
    gl6 % 357120 = 0 ∧ gl6 % 166656 = 0 ∧ gl6 % 468720 = 0 := by
  decide
