-- Prove2me | Theorems.hex_0c.hex_55.Thm_DensityHalesJewett_firstFailurePiece_pairwiseDisjoint
-- name    : DensityHalesJewett.firstFailurePiece_pairwiseDisjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:49:49.77978+00:00
-- url     : https://prove2.me/theorems/0c55e5bd-ecd1-5799-ad00-a4a41aef3177
-- title:
--   Density Hales Jewett: first Failure Piece pairwise Disjoint
-- statement:
--   Distinct first-failure pieces are pairwise disjoint.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L449-L455
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L449-L455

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

theorem DensityHalesJewett.firstFailurePiece_pairwiseDisjoint {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint fun i ↦ (firstFailurePiece C i : Set X) := by sorry
