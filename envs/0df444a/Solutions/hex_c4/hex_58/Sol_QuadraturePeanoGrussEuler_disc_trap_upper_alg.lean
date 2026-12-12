-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.disc_trap_upper_alg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:25:44.270359+00:00
-- url     : https://prove2.me/submissions/2dd60919-04e9-467a-970e-608683274cb7

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution (n S f0 fn f2n s1 s2 : Int)
    (hlin : 2 * S = (n - 1) * (n - 1 + 1))
    (hup : n * (s1 + s2) ≤ (n * (n - 1) - S) * f0 + n * (n - 1) * fn + S * f2n) :
    n * (f0 + 2 * s1 + 2 * fn + 2 * s2 + f2n) ≤ n * (n * (f0 + 2 * fn + f2n)) := by
  have h2 := Int.mul_le_mul_of_nonneg_left hup (by omega : (0 : Int) ≤ 2)
  have hL : 2 * (n * (s1 + s2)) = n * (2 * s1 + 2 * s2) := by grind
  have hR : 2 * ((n * (n - 1) - S) * f0 + n * (n - 1) * fn + S * f2n)
      = n * (n - 1) * (f0 + 2 * fn + f2n) := by grind
  have hG : n * (n * (f0 + 2 * fn + f2n)) - n * (f0 + 2 * s1 + 2 * fn + 2 * s2 + f2n)
      = n * (n - 1) * (f0 + 2 * fn + f2n) - n * (2 * s1 + 2 * s2) := by grind
  omega
