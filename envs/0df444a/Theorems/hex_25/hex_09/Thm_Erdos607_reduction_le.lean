-- Prove2me | Theorems.hex_25.hex_09.Thm_Erdos607_reduction_le
-- name    : Erdos607.reduction_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:18:37.48653+00:00
-- url     : https://prove2.me/theorems/25097bd5-b74e-5fd9-94d7-44d60e9b00b9
-- title:
--   Erdos607: reduction le
-- statement:
--   The achievable set is contained in (the image of) pbdProfileSets n,
--       and hence its cardinality is bounded by (pbdProfileSets n).card.
--
--   Source: https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean#L415-L426
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean#L415-L426

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607

theorem Erdos607.reduction_le (n : ℕ) :
    (achievable n).ncard ≤ (pbdProfileSets n).card := by sorry
