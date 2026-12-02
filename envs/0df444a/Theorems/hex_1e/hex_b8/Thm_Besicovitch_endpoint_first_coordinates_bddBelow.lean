-- Prove2me | Theorems.hex_1e.hex_b8.Thm_Besicovitch_endpoint_first_coordinates_bddBelow
-- name    : Besicovitch.endpoint_first_coordinates_bddBelow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:50.830733+00:00
-- url     : https://prove2.me/theorems/1eb8ba21-d827-59e8-b08b-e705ea843af2
-- title:
--   Besicovitch: endpoint first coordinates bdd Below
-- statement:
--   The first coordinates of endpoint pairs have a uniform rational lower bound.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L209-L213
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L209-L213

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.endpoint_first_coordinates_bddBelow :
    BddBelow {c : ℝ | ∃ B : ℝ, IsEndpointPair c B} := by sorry
