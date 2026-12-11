-- Prove2me | solution 2 for HeisenbergSU3Chasms.heisenberg_prime_spectrum_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:06:03.701318+00:00
-- url     : https://prove2.me/submissions/3552176a-b960-4a79-8bb4-8784cf64005f

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (p lam : Rat) :
    (lam - (1 + p)) * (lam - (p - 1)) - (p - 1) = (lam - p) * (lam - p) - p := by
  grind
