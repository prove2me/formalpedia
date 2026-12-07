-- Prove2me | solution 2 for ULHC.TF.deg_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:30.618395+00:00
-- url     : https://prove2.me/submissions/26fee9fd-6bc6-4218-8f76-6033ef341848

import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Definitions.hex_5f.hex_11.Def_ULHC_TwoFactor
set_option autoImplicit true
open ULHC
open Finset
open ULHC.TF
theorem solution (z : Pt) : deg ∅ z = 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
