-- Prove2me | Theorems.hex_05.hex_05.Thm_Besicovitch_IsEndpointPair_radicands_pos
-- name    : Besicovitch.IsEndpointPair.radicands_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:49.618775+00:00
-- url     : https://prove2.me/theorems/05053e70-9a49-534e-9c40-7d0bd2b5b6bd
-- title:
--   Is Endpoint Pair: radicands pos
-- statement:
--   Both radicands in an endpoint pair are strictly positive.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L69-L90
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L69-L90

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.IsEndpointPair.radicands_pos {c B : ℝ} (h : IsEndpointPair c B) :
    0 < (B ^ 2 - 1) / 2 ∧
      0 < (B ^ 2 + (4 * c ^ 2 - 2 * c - B) ^ 2) / 2 - c ^ 2 := by sorry
