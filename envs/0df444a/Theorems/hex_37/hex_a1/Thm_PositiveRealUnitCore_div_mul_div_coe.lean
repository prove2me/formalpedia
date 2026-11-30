-- Prove2me | Theorems.hex_37.hex_a1.Thm_PositiveRealUnitCore_div_mul_div_coe
-- name    : PositiveRealUnitCore.div_mul_div_coe
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:46:23.30554+00:00
-- url     : https://prove2.me/theorems/37a11e9e-e748-4fee-a893-672b823b42ef
-- title:
--   Unit ratios compose after coercion to real numbers
-- statement:
--   Let $U$ be a unit type with a bijective representation by positive real magnitudes, and write $v(x)$ for the magnitude of $x\in U$. For $x,y,z\in U$, the quotients are formed as nonnegative-real unit ratios and then included in $\mathbb R$ by $\iota$.
--
--   $$
--   \iota(x/y)\,\iota(y/z)=\iota(x/z).
--   $$
--
--   This is the conversion-ratio composition rule for formulas whose scalars are real.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Units/PositiveRealUnit.lean#L101-L105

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

theorem PositiveRealUnitCore.div_mul_div_coe (x y z : U) :
    (x / y : ℝ) * (y / z : ℝ) = x / z := by sorry
