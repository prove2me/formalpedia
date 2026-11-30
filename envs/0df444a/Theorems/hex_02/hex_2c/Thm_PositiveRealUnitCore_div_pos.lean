-- Prove2me | Theorems.hex_02.hex_2c.Thm_PositiveRealUnitCore_div_pos
-- name    : PositiveRealUnitCore.div_pos
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:45:39.700473+00:00
-- url     : https://prove2.me/theorems/022cdb2e-8dc8-5ff6-ad8b-cc88559439be
-- title:
--   A ratio of two units is strictly positive
-- statement:
--   Let $U$ be a unit type with a bijective representation by positive real magnitudes, and write $v(x)$ for the magnitude of $x\in U$. For units $x,y\in U$, division in $U$ returns a nonnegative real ratio.
--
--   $$
--   0<x/y.
--   $$
--
--   Strict positivity is preserved when converting between two units of the same type.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Units/PositiveRealUnit.lean#L73-L77

import Definitions.hex_dc.hex_4b.Def_Physlib_Units_PositiveRealUnit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Copyright (c) 2026 Hirotaka Monya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Hirotaka Monya
-/

/-!
# A. Shared arithmetic for positive-real unit types

`PositiveRealUnitCore` records a unit magnitude and its inverse construction.
Each concrete unit declares this instance explicitly and keeps its own structure.
The inhabited and same-type division instances, rescaling operation, and arithmetic
laws are provided generically. No command or type-specific lemma wrappers are needed.

The arithmetic is adapted from the existing unit modules by Joseph Tooby-Smith.
This interface describes an individual unit type, independently of the selection
and combination of units by `UnitMagnitudeCatalog` and `UnitSystem`.
-/

open NNReal

/-!
## A.1. Representation and instances
-/

open PositiveRealUnitCore

variable {U : Type} [PositiveRealUnitCore U]

/-!
## A.2. Unit ratios
-/

theorem PositiveRealUnitCore.div_pos (x y : U) : (0 : NNReal) < x / y := by sorry
