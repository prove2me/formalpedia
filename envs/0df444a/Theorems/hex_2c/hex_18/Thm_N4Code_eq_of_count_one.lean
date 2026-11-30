-- Prove2me | Theorems.hex_2c.hex_18.Thm_N4Code_eq_of_count_one
-- name    : N4Code.eq_of_count_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:21.028806+00:00
-- url     : https://prove2.me/theorems/2c18c29d-28c7-53d5-8cc2-349ba1678166
-- title:
--   N4 Code: eq of count one
-- statement:
--   If a type has count one, all positions of that type coincide.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8027-L8041
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8027-L8041

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.eq_of_count_one {n : ℕ} {C : Code n} {u v : Fin n} {i : ℕ}
    (hcnt : count C i = 1) (hu : colVal (C u) = i) (hv : colVal (C v) = i) : u = v := by sorry
