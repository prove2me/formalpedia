-- Prove2me | solution 1 for HeisenbergSU3Chasms.heisenberg_prime_spectrum_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:03:59.185361+00:00
-- url     : https://prove2.me/submissions/f7cecfc4-d507-4a20-a5d2-c7e56459dda3

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms
theorem solution (p lam : Rat) :
    (lam - (1 + p)) * (lam - (p - 1)) - (p - 1) = (lam - p) * (lam - p) - p := by
  first
    | (intros; grind)
    | grind
    | (intros; simp only []; grind)
    | (intro p q disc lam; subst_vars; grind)
    | (simp only []; decide)
