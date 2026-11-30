-- Prove2me | Theorems.hex_32.hex_43.Thm_N4Code_alpha5_cumulative_eq_threshold
-- name    : N4Code.alpha5_cumulative_eq_threshold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:19:25.518056+00:00
-- url     : https://prove2.me/theorems/3243dbfa-fdb2-41a7-81d2-4162bde7947a
-- title:
--   N4 Code: alpha5 cumulative eq threshold
-- statement:
--   Collapse `∑_{i < d} α⁵(i)` into a single triple sum over `(w3,w5,w6)`
--   with the cumulative condition `dRow3 < d` (the first step of the paper's
--   reduction from `eq:alpha5i` to `eq:115`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1194-L1242
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1194-L1242

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.alpha5_cumulative_eq_threshold {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1) :
    (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i) =
      ∑ w3 ∈ Finset.Icc 0 (count C 3),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if Y5WeightCond C w3 w5 w6 ∧ dRow3Less C w3 w5 w6 d then
              Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by sorry
