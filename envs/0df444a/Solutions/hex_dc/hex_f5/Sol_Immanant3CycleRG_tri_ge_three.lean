-- Prove2me | solution 1 for Immanant3CycleRG.tri_ge_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:56:38.436454+00:00
-- url     : https://prove2.me/submissions/b0785c94-825e-499e-8e01-765cb670b1ed

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5
import Theorems.hex_94.hex_12.Thm_Immanant3CycleRG_two_mul_tri

open Immanant3CycleRG

theorem solution (r : Nat) (hr : 2 ≤ r) : 3 ≤ tri r := by
  have hmul : 2 * 3 ≤ r * (r + 1) := Nat.mul_le_mul hr (by omega)
  have h2 := two_mul_tri r
  omega
