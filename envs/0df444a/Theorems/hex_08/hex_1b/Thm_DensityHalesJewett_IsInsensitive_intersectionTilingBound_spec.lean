-- Prove2me | Theorems.hex_08.hex_1b.Thm_DensityHalesJewett_IsInsensitive_intersectionTilingBound_spec
-- name    : DensityHalesJewett.IsInsensitive.intersectionTilingBound_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:47:24.828558+00:00
-- url     : https://prove2.me/theorems/081b2f93-e618-5308-853d-b30a71ee29d2
-- title:
--   Is Insensitive: intersection Tiling Bound spec
-- statement:
--   The selected intersection-tiling bound satisfies the tiling predicate in every larger
--   dimension.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Insensitive.lean#L1319-L1328
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Insensitive.lean#L1319-L1328

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.IsInsensitive

theorem DensityHalesJewett.IsInsensitive.intersectionTilingBound_spec (k r m n : ℕ) (hDHJ : HasDensityHJ k)
    (hr₀ : 1 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β)
    (hn : intersectionTilingBound k r m β ≤ n) :
    IntersectionTilingSufficient k r m β n := by sorry
