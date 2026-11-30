-- Prove2me | Theorems.hex_06.hex_ad.Thm_DiscreteTiling_TileSetFunction_toVarTileSetFunction_apply
-- name    : DiscreteTiling.TileSetFunction.toVarTileSetFunction_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T05:55:29.02845+00:00
-- url     : https://prove2.me/theorems/06ad2862-1efd-4c9f-b089-e38cc464d9f6
-- title:
--   Tile Set Function: to Var Tile Set Function apply
-- statement:
--   The Tile Set Function construction uses the to Var Tile Set Function apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jsm28/AperiodicMonotilesLean/blob/b98c45401bd7d9017175ab2dc20cc8759e2b7c4b/AM/Mathlib/Combinatorics/Tiling/Function/Basic.lean#L336-L338
-- source:
--   https://github.com/jsm28/AperiodicMonotilesLean/blob/b98c45401bd7d9017175ab2dc20cc8759e2b7c4b/AM/Mathlib/Combinatorics/Tiling/Function/Basic.lean#L336-L338

module
public import Definitions.hex_cb.hex_9c.Def_AM_Mathlib_Combinatorics_Tiling_TileSet
public import Definitions.hex_67.hex_fd.Def_AM_Mathlib_Combinatorics_Tiling_Function_Basic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Pointwise
variable {G X Y ιₚ : Type*} [Group G] [MulAction G X] [MulAction G Y]
universe u
variable {ps : Protoset G X ιₚ} {ιᵤ ιᵤ' : Type u} {ιₜ ιₜ' Eᵤ α β γ : Type*}
variable {H : Subgroup G}
variable [EquivLike Eᵤ ιᵤ' ιᵤ]
open DiscreteTiling.TileSetFunction

theorem DiscreteTiling.TileSetFunction.toVarTileSetFunction_apply (f : TileSetFunction ps α H) (y : Y) (t : TileSet ps ιₜ) :
    f.toVarTileSetFunction Y y t = f t := by sorry

attribute [defeq] DiscreteTiling.TileSetFunction.toVarTileSetFunction_apply
