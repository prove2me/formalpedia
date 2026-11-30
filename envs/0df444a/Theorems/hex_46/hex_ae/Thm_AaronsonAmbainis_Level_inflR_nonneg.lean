-- Prove2me | Theorems.hex_46.hex_ae.Thm_AaronsonAmbainis_Level_inflR_nonneg
-- name    : AaronsonAmbainis.Level.inflR_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T22:37:23.152248+00:00
-- url     : https://prove2.me/theorems/46aebc92-4081-4229-8ab8-44152e8a4fb6
-- title:
--   Level: infl R nonneg
-- statement:
--   The Level construction uses the infl R nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/physical-superintelligence/aaronson-ambainis/blob/2a6ceaef872ae993708950f951989134084b851a/AaronsonAmbainis/Level/Basic.lean#L99-L101
-- source:
--   https://github.com/physical-superintelligence/aaronson-ambainis/blob/2a6ceaef872ae993708950f951989134084b851a/AaronsonAmbainis/Level/Basic.lean#L99-L101

import Definitions.hex_e7.hex_86.Def_AaronsonAmbainis_TwoSided_Basic
import Definitions.hex_11.hex_5a.Def_AaronsonAmbainis_Level_Basic
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.Level
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem AaronsonAmbainis.Level.inflR_nonneg (f : Cube ι → ℝ) (j : ι) : 0 ≤ inflR f j := by sorry
