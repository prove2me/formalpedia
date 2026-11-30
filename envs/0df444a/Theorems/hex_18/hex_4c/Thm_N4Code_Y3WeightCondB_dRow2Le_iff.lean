-- Prove2me | Theorems.hex_18.hex_4c.Thm_N4Code_Y3WeightCondB_dRow2Le_iff
-- name    : N4Code.Y3WeightCondB_dRow2Le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:58:56.94711+00:00
-- url     : https://prove2.me/theorems/184cc6c1-aea4-40c5-a10f-a054c8d7bb41
-- title:
--   N4 Code: Y3 Weight Cond B d Row2 Le iff
-- statement:
--   The `Y3WeightCondB ∧ dRow2 ≤ d` condition is equivalent to
--   `w5 = w5ArgY3` together with the pre-reflection 2D `W3mem`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1815-L1874
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1815-L1874

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y3WeightCondB_dRow2Le_iff {n : ℕ} (C : Code n) (d w3 w5 w6 : ℕ)
    (hpar53 : Even (count C 5) ↔ Even (count C 3)) (h35 : count C 3 ≤ count C 5)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (h1 : count C 1 = 1)
    (hw3 : w3 ≤ count C 3) (hw6 : w6 ≤ count C 6) :
    (Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d) ↔
      (w5 = w5ArgY3 C w3 ∧ W3mem C d w3 w6) := by sorry
