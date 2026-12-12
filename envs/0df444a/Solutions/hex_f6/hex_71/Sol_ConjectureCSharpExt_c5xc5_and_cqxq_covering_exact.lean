-- Prove2me | solution 1 for ConjectureCSharpExt.c5xc5_and_cqxq_covering_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:28:10.193621+00:00
-- url     : https://prove2.me/submissions/04c25659-3cd4-482a-a80f-c29e9334eff7

import Definitions.hex_28.hex_b3.Def_ConjectureCSharpExt_94DRKF

open ConjectureCSharpExt

theorem solution (q : Nat) :
    (25 + 6 = 1 + 6 * 5 ∧ 5 * (6 * 5) = 6 * 25) ∧
    (q * q + (q + 1) = 1 + (q + 1) * q) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rw [Nat.add_mul, Nat.one_mul]
  omega
