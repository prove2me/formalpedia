-- Prove2me | Theorems.hex_36.hex_14.Thm_N4Code_class1_psi_nonneg_c3zero
-- name    : N4Code.class1_psi_nonneg_c3zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:45:10.68186+00:00
-- url     : https://prove2.me/theorems/3614853a-43d2-4de1-bd7c-7a69ce79de08
-- title:
--   N4 Code: class1 psi nonneg c3zero
-- statement:
--   With |3| = 0, Ψ_d ≥ 0 for all d (thm:301 Class-I-a): below (n−1)/2 the
--   α⁵ sum vanishes (eq. 5yc1), and above it the binomial core applies.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4928-L4993
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4928-L4993

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_psi_nonneg_c3zero {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hodd1 : Odd (count C 1)) :
    Psi C t d ≥ 0 := by sorry
