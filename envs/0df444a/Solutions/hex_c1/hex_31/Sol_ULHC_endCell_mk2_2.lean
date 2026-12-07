-- Prove2me | solution 2 for ULHC.endCell_mk2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:58.025801+00:00
-- url     : https://prove2.me/submissions/d875b037-053c-41a8-acfe-76f260a96345

import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_b1.hex_d4.Def_ULHC_Complete
import Definitions.hex_ee.hex_47.Def_ULHC_NearCA
set_option autoImplicit true
open ULHC
open Finset
theorem solution (c : Pt) (s : Side) (k : ℕ) : endCell ⟨c, s, k + 2⟩ = cellJ c s (k + 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
