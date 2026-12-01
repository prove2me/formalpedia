-- Prove2me | Theorems.hex_1b.hex_dc.Thm_NotCongruentOne_not_minimal
-- name    : NotCongruentOne.not_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:57.259148+00:00
-- url     : https://prove2.me/theorems/1bdcbcb2-7ac3-5219-91f1-b5911a954f3f
-- title:
--   Not Congruent One: not minimal
-- statement:
--   The Not Congruent One construction uses the not minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L152-L231
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L152-L231

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
set_option autoImplicit true
open NotCongruentOne

theorem NotCongruentOne.not_minimal {x y z : ℤ} (h : Minimal x y z) : False := by sorry
