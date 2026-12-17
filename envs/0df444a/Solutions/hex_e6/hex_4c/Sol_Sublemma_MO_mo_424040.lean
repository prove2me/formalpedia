-- Prove2me | solution 1 for Sublemma.MO.mo_424040
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:06:14.612709+00:00
-- url     : https://prove2.me/submissions/306b023d-a315-4cbe-82b5-313e54e8f85e

import Mathlib
import Definitions.hex_4c.hex_19.Def_Sublemma_Rem_mo_424040

set_option autoImplicit false

open Problem

theorem solution : ∀ n ∈ Finset.Icc 1 7, count n = [1, 1, 1, 2, 3, 6, 11].getD (n - 1) 0 := by
  decide +kernel
