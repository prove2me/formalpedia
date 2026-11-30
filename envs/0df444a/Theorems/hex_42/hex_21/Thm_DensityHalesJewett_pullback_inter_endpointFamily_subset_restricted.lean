-- Prove2me | Theorems.hex_42.hex_21.Thm_DensityHalesJewett_pullback_inter_endpointFamily_subset_restricted
-- name    : DensityHalesJewett.pullback_inter_endpointFamily_subset_restricted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:51:44.071492+00:00
-- url     : https://prove2.me/theorems/42212bc0-e40c-5fe7-9b0c-0fe363c68a7f
-- title:
--   Density Hales Jewett: pullback inter endpoint Family subset restricted
-- statement:
--   In a line-free ambient family, a word lying both in its pullback and in every endpoint family
--   cannot use the final alphabet letter.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L220-L252
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L220-L252

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett

theorem DensityHalesJewett.pullback_inter_endpointFamily_subset_restricted {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (hfree : IsLineFree A) :
    pullback V A ∩ IsInsensitive.intersection (endpointFamily A V) ⊆
      restrictedParameterWords k m := by sorry
