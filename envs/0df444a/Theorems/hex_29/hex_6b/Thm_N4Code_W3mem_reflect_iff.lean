-- Prove2me | Theorems.hex_29.hex_6b.Thm_N4Code_W3mem_reflect_iff
-- name    : N4Code.W3mem_reflect_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:57:39.145152+00:00
-- url     : https://prove2.me/theorems/296b8eda-b69b-4c6b-b553-ce20a1a6eb1d
-- title:
--   N4 Code: W3mem reflect iff
-- statement:
--   The paper's reflection `φ(w3,w6) = (w6-r, w3+r)` with `r = (|6|-|3|)/2`
--   maps `W3mem` bijectively onto `W3primeMem`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1779-L1811
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1779-L1811

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.W3mem_reflect_iff {n : ℕ} (C : Code n) (d w3 w6 : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6)) (h36 : count C 3 ≤ count C 6) :
    W3mem C d w3 w6 ↔
      W3primeMem C d (w6 - (count C 6 - count C 3) / 2) (w3 + (count C 6 - count C 3) / 2) := by sorry
