-- Prove2me | Theorems.hex_46.hex_ac.Thm_N4Code_class1_alpha5_sum_zero
-- name    : N4Code.class1_alpha5_sum_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:10:40.689543+00:00
-- url     : https://prove2.me/theorems/46ace8d1-8e9c-47a2-9c7d-99b934ee0e5c
-- title:
--   N4 Code: class1 alpha5 sum zero
-- statement:
--   With |3| = 0 the W5 set is empty, so the cumulative α⁵ sum is zero.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2775-L2802
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2775-L2802

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_alpha5_sum_zero {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (_hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (_h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (h0 : count C 3 = 0) :
    (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i) = 0 := by sorry
