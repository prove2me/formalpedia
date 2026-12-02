-- Prove2me | Theorems.hex_1c.hex_bf.Thm_Besicovitch_barC_mem_isolation_box
-- name    : Besicovitch.barC_mem_isolation_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:16:16.076531+00:00
-- url     : https://prove2.me/theorems/1cbffc92-2ebd-58a8-9548-61166aeb4166
-- title:
--   Besicovitch: bar C mem isolation box
-- statement:
--   The rational chord lies in an explicit isolation box.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RationalChord.lean#L41-L43
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RationalChord.lean#L41-L43

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.barC_mem_isolation_box :
    13867999999999999 / 10 ^ 16 < barC ∧ barC < 13868000000000001 / 10 ^ 16 := by sorry
