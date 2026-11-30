-- Prove2me | Theorems.hex_19.hex_3d.Thm_PositiveRealUnitCore_units_smul_eq_scale
-- name    : PositiveRealUnitCore.units_smul_eq_scale
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:45:56.355835+00:00
-- url     : https://prove2.me/theorems/193d569c-eff7-53b7-a004-4c4ee489d21f
-- title:
--   The action of a nonnegative-real unit is positive rescaling
-- statement:
--   Let $U$ be a unit type with a bijective representation by positive real magnitudes, and write $v(x)$ for the magnitude of $x\in U$. Let $a$ be a multiplicative unit of the nonnegative reals, let $r(a)>0$ be its underlying scalar viewed in $\mathbb R$, and let $x\in U$. Write $a\cdot x$ for the scalar action and $\operatorname{scale}$ for positive rescaling.
--
--   $$
--   a\cdot x=\operatorname{scale}(r(a),x).
--   $$
--
--   This connects the multiplicative scalar action to the API for rescaling by a positive real number.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Units/PositiveRealUnit.lean#L149-L155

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

/-!
## A.3. Positive rescaling
-/

theorem PositiveRealUnitCore.units_smul_eq_scale (u : ℝ≥0ˣ) (x : U) :
    u • x = scale ((u : ℝ≥0) : ℝ) x (by
      have hu : ((u : ℝ≥0) : ℝ) ≠ 0 := by simp [Units.ne_zero u]
      exact lt_of_le_of_ne (by positivity) (Ne.symm hu)) := by sorry
