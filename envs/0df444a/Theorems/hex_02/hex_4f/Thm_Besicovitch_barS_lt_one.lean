-- Prove2me | Theorems.hex_02.hex_4f.Thm_Besicovitch_barS_lt_one
-- name    : Besicovitch.barS_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:16:30.793557+00:00
-- url     : https://prove2.me/theorems/024f37a6-6a55-5a87-8724-bc27cc423efc
-- title:
--   Besicovitch: bar S lt one
-- statement:
--   The rational threshold is below one.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RationalChord.lean#L66-L66
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RationalChord.lean#L66-L66

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.barS_lt_one : barS < 1 := by sorry
