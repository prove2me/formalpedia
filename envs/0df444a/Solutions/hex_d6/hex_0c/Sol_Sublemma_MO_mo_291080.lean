-- Prove2me | solution 1 for Sublemma.MO.mo_291080
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:45:02.635117+00:00
-- url     : https://prove2.me/submissions/3eb77b27-b5b7-4c02-b77b-6dde626539d8

import Mathlib
import Definitions.hex_01.hex_69.Def_Sublemma_Rem_mo_291080

set_option autoImplicit false

open Problem

theorem solution : r 2 = 1 ∧ r 3 = 2 ∧ r 6 = 5 ∧ Nat.Coprime 2 3 ∧
    r (2*3) ≠ r 2 * r 3 := by
  decide
