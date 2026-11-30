-- Prove2me | Theorems.hex_2b.hex_1d.Thm_DensityHalesJewett_incrementBound_spec
-- name    : DensityHalesJewett.incrementBound_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:57:36.931006+00:00
-- url     : https://prove2.me/theorems/2b1d361d-3de6-5925-a7c7-068a8687943a
-- title:
--   Density Hales Jewett: increment Bound spec
-- statement:
--   Select one working dimension supporting both structured correlation and the final tiling
--   argument.
--
--   The bound simultaneously leaves enough ambient coordinates for the many-lines construction and
--   makes the resulting parameter cube large enough for the insensitive-intersection construction and
--   for tiling that intersection by `d`-subspaces.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement.lean#L60-L71
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement.lean#L60-L71

module
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett

theorem DensityHalesJewett.incrementBound_spec {k d : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k) (hd : 1 ≤ d)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {n : ℕ} (hn : incrementBound k d δ ≤ n) :
    ∃ m, 1 ≤ m ∧
      insensitiveIntersectionDimension k δ ≤ m ∧
      manyLinesBound k m δ ≤ n ∧
      IsInsensitive.intersectionTilingBound k k d
        (Parameters.γ k δ ^ 2 / (4 * (k : ℝ))) ≤ m := by sorry
