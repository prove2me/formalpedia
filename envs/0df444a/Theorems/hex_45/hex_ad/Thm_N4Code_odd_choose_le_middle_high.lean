-- Prove2me | Theorems.hex_45.hex_ad.Thm_N4Code_odd_choose_le_middle_high
-- name    : N4Code.odd_choose_le_middle_high
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:53:42.244759+00:00
-- url     : https://prove2.me/theorems/45ad0f28-2931-5ea7-b2e1-32f731c99d64
-- title:
--   N4 Code: odd choose le middle high
-- statement:
--   For odd |5|, C(|5|,r) ≤ C(|5|,(|5|+1)/2) (the middle binomial).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5553-L5565
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5553-L5565

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.odd_choose_le_middle_high {c5 r : ℕ} (hodd : Odd c5) :
    Nat.choose c5 r ≤ Nat.choose c5 ((c5 + 1) / 2) := by sorry
