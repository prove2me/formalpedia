-- Prove2me | solution 1 for HypergraphSreChasm.alt_kernel_codim_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:48:46.476429+00:00
-- url     : https://prove2.me/submissions/91c383bd-bc06-434f-b5c5-ef607031f8e0

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution (d r : Nat) (hr : r ≤ d) :
    r * (r - 1) + 2 * r * (d - r) + r * (r + 1) = 2 * r * d := by
  cases r with
  | zero => simp
  | succ k =>
    have h1 : (k + 1) - 1 = k := by omega
    rw [h1]
    have h2 : d - (k + 1) + (k + 1) = d := by omega
    have h3 : 2 * (k + 1) * (d - (k + 1)) + 2 * (k + 1) * (k + 1) = 2 * (k + 1) * d := by
      rw [← Nat.mul_add, h2]
    have h4 : (k + 1) * k + (k + 1) * (k + 1 + 1) = 2 * (k + 1) * (k + 1) := by
      grind
    omega
