-- Prove2me | Theorems.hex_20.hex_00.Thm_Besicovitch_c_lower_le_cStar
-- name    : Besicovitch.c_lower_le_cStar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:51.143698+00:00
-- url     : https://prove2.me/theorems/20001884-0f5a-5ae4-a5d6-145c3b28651c
-- title:
--   Besicovitch: c lower le c Star
-- statement:
--   The lower endpoint of the isolation box is a lower bound for `cStar`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L216-L223
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L216-L223

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.c_lower_le_cStar (h : ∃ c B : ℝ, IsEndpointPair c B) :
    13866128436518096 / 10 ^ 16 ≤ cStar := by sorry
