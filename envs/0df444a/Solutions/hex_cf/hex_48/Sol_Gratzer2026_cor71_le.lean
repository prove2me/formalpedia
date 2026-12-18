-- Prove2me | solution 1 for Gratzer2026.cor71_le
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:53:38.630029+00:00
-- url     : https://prove2.me/submissions/4377b8f9-88f7-47f0-ae45-d0d90a85413e

import Theorems.hex_16.hex_57.Thm_Gratzer2026_part1_bound
import Theorems.hex_5e.hex_5d.Thm_Gratzer2026_qd_eq_cd_sq
import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

open Gratzer2026

theorem solution {L : Type*} [Lattice L] [Fintype L] (S : Sublattice L) (hS : (S : Set L).Nonempty) :
    qd L * 2 ^ (2 * max (Nat.card {x : L // JoinReducible x} - Nat.card {x : S // JoinReducible x}) (Nat.card {x : L // MeetReducible x} - Nat.card {x : S // MeetReducible x})) ≤ qd S := by
  rw [qd_eq_cd_sq,qd_eq_cd_sq,mul_comm 2,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by unfold cd; positivity) (part1_bound S hS) _
