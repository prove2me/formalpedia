-- Prove2me | Theorems.hex_41.hex_59.Thm_Besicovitch_isOpen_rootBallUnion
-- name    : Besicovitch.isOpen_rootBallUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:49.985155+00:00
-- url     : https://prove2.me/theorems/4159de1f-3c1e-54ad-ba03-aa9e35244d5c
-- title:
--   Besicovitch: is Open root Ball Union
-- statement:
--   The common root-ball union is open.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/RootBalls.lean#L27-L29
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/RootBalls.lean#L27-L29

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_cc.hex_1e.Def_Besicovitch_BPC_RootBalls
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]

theorem Besicovitch.isOpen_rootBallUnion (x y : X) (r : ℝ) :
    IsOpen (rootBallUnion x y r) := by sorry
