-- Prove2me | Theorems.hex_1c.hex_e4.Thm_N4Code_Y5LowCond_c3one_imp_region
-- name    : N4Code.Y5LowCond_c3one_imp_region
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:55:31.622363+00:00
-- url     : https://prove2.me/theorems/1ce4e612-6e5e-43e2-b0a5-d059d38d69fd
-- title:
--   N4 Code: Y5 Low Cond c3one imp region
-- statement:
--   The low Y5 conditions force the eq:of4 region on (w1′, w6) (paper
--   eq. 11 → eq. of4; direct algebra, no parity).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5602-L5622
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5602-L5622

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5LowCond_c3one_imp_region {n : ℕ} (C : Code n) (w1 w5 w6 : ℕ)
    (hw1le : w1 ≤ count C 1) (hw6le : w6 ≤ count C 6)
    (hcond : Y5LowCondC3one C w1 w5 w6) :
    count C 6 + 3 ≤ 2 * w6 ∧
      2 * (count C 1 - w1 + 1) + 2 * w6 + 2 ≤ count C 1 + count C 6 := by sorry
