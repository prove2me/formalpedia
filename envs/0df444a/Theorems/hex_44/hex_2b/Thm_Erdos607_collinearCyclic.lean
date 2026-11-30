-- Prove2me | Theorems.hex_44.hex_2b.Thm_Erdos607_collinearCyclic
-- name    : Erdos607.collinearCyclic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:18:43.244843+00:00
-- url     : https://prove2.me/theorems/442b7d55-5ecd-48c8-bdee-afaaac635e75
-- title:
--   Erdos607: collinear Cyclic
-- statement:
--   collinear p x y ↔ collinear x y p (cyclic invariance).
--
--   Source: https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean#L32-L34
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean#L32-L34

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607

theorem Erdos607.collinearCyclic (p x y : ℝ × ℝ) : collinear p x y ↔ collinear x y p := by sorry
