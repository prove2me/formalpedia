-- Prove2me | solution 1 for HeisenbergSU3Chasms.heisenberg_semiprime_d15_rational_root
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:03:47.374913+00:00
-- url     : https://prove2.me/submissions/54ec9880-5194-4d95-8403-8dd965ab19ab

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms
theorem solution :
    let p : Rat := 3
    let q : Rat := 5
    let disc : Rat := 4*p*p*q*q + 4*p*p*q + 4*p*q*q + p*p + q*q - 46*p*q + 24*p + 24*q - 16
    let lam : Rat := -35 / 2
    disc = 30 * 30 ∧
    (-4 * lam * lam - 4 * lam * p * q + 4 * lam * p + 4 * lam * q + 8 * lam +
     3 * p * p * q * q + 6 * p * p * q + 6 * p * q * q - 44 * p * q + 20 * p + 20 * q - 20) = 0 := by
  first
    | (intros; grind)
    | grind
    | (intros; simp only []; grind)
    | (intro p q disc lam; subst_vars; grind)
    | (simp only []; decide)
