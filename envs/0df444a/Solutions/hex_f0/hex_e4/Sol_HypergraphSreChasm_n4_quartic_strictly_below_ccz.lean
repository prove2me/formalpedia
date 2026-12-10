-- Prove2me | solution 1 for HypergraphSreChasm.n4_quartic_strictly_below_ccz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:50:45.1499+00:00
-- url     : https://prove2.me/submissions/a03addd2-216e-4184-8eb5-bb6bda11e51f

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution :
    (1 + 15 + 16 : Nat) = 32 ∧
    32 * 2 ^ 11 = 65536 ∧
    (11 * 512 : Nat) < 197 * 32 ∧
    (197 : Nat) < 512 ∧
    (19 * 32 : Nat) < 11 * 64 := by
  decide
