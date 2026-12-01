-- Prove2me | Theorems.hex_0e.hex_cb.Thm_NotCongruentOne_exists_minimal
-- name    : NotCongruentOne.exists_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:42.475436+00:00
-- url     : https://prove2.me/theorems/0ecbc1c7-c0d5-5dac-8ec0-62718f485b30
-- title:
--   Not Congruent One: exists minimal
-- statement:
--   The Not Congruent One construction uses the exists minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L38-L45
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L38-L45

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
set_option autoImplicit true
open NotCongruentOne

theorem NotCongruentOne.exists_minimal {x y z : ℤ} (h : Sol x y z) : ∃ x0 y0 z0, Minimal x0 y0 z0 := by sorry
