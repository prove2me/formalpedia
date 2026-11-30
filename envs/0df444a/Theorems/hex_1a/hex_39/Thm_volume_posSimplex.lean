-- Prove2me | Theorems.hex_1a.hex_39.Thm_volume_posSimplex
-- name    : volume_posSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:33.885732+00:00
-- url     : https://prove2.me/theorems/1a394658-7988-43b7-b6c4-63a7f77bb430
-- title:
--   volume pos Simplex: volume pos Simplex
-- statement:
--   The volume of the positive simplex indexed by `α` is
--   `r ^ Fintype.card α / (Fintype.card α)!`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L345-L397
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L345-L397

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section

theorem volume_posSimplex (α : Type*) [Fintype α] (r : ℝ) (hr : 0 ≤ r) :
    volume (posSimplex α r) =
      ENNReal.ofReal r ^ Fintype.card α / Nat.factorial (Fintype.card α) := by sorry
