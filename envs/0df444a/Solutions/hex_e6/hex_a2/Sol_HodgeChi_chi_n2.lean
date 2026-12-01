-- Prove2me | solution 1 for HodgeChi.chi_n2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:26.348836+00:00
-- url     : https://prove2.me/submissions/fb9b9484-3866-44f2-9e1b-de30f60e341e

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (d : ℚ) :
    d ^ 3 - 4 * d ^ 2 + 6 * d = 6 * d - 4 * d ^ 2 + d ^ 3 := by ring
end HodgeChi
