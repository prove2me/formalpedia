-- Prove2me | solution 1 for TransitiveTournamentPGST.euler_nonpivot_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:21:27.747677+00:00
-- url     : https://prove2.me/submissions/9695ba88-0c7e-462a-95f2-6c9535b8a9ee

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (p e : Nat) (he : e ≥ 1) :
    p ^ e - p ^ (e - 1) = (p - 1) * p ^ (e - 1) := by
  have hpe : p ^ e = p * p ^ (e - 1) := by
    cases e with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpe, Nat.sub_mul, Nat.one_mul]
