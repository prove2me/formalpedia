-- Prove2me | Theorems.hex_19.hex_a1.Thm_GleasonFinite_isPositive_iff
-- name    : GleasonFinite.isPositive_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:34:36.440241+00:00
-- url     : https://prove2.me/theorems/19a13752-51c5-5955-aaa8-d2111ca70fd9
-- title:
--   Gleason Finite: is Positive iff
-- statement:
--   An operator is positive exactly when its matrix is positive semidefinite.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Bridge.lean#L69-L72
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Bridge.lean#L69-L72

module
public import Definitions.hex_59.hex_be.Def_GleasonFinite_Defs
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_40.hex_83.Def_GleasonFinite_Bridge
set_option autoImplicit false
@[expose] public section
public section
open LeanEval.Analysis Module
open scoped ComplexOrder
open GleasonFinite
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

theorem GleasonFinite.isPositive_iff (A : H →L[ℂ] H) :
    A.IsPositive ↔ (toMat A).PosSemidef := by sorry
