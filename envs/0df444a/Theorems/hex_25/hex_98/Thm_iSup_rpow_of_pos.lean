-- Prove2me | Theorems.hex_25.hex_98.Thm_iSup_rpow_of_pos
-- name    : iSup_rpow_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:14:52.875129+00:00
-- url     : https://prove2.me/theorems/2598cbff-886a-4e86-8e7e-e4da251777cf
-- title:
--   i Sup rpow of pos: i Sup rpow of pos
-- statement:
--   The i Sup rpow of pos construction uses the i Sup rpow of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Basic.lean#L48-L50
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Basic.lean#L48-L50

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
set_option autoImplicit false

theorem iSup_rpow_of_pos {ι : Sort*} {r : ℝ} (hr : r > 0) (f : ι → ENNReal) :
    (⨆ (i : ι), f i) ^ r = ⨆ (i : ι), f i ^ r := by sorry
