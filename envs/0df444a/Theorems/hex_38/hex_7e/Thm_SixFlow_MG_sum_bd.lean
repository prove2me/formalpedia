-- Prove2me | Theorems.hex_38.hex_7e.Thm_SixFlow_MG_sum_bd
-- name    : SixFlow.MG.sum_bd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:58:14.782455+00:00
-- url     : https://prove2.me/theorems/387ef9bd-0eaf-5aba-a9f3-3b392caece61
-- title:
--   MG: sum bd
-- statement:
--   The total net inflow vanishes.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L132-L137
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L132-L137

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}

theorem SixFlow.MG.sum_bd (f : E → A) : ∑ v, M.bd f v = 0 := by sorry
