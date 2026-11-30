-- Prove2me | Theorems.hex_09.hex_bc.Thm_Dimension_inv_exponent
-- name    : Dimension.inv_exponent
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:43:08.245812+00:00
-- url     : https://prove2.me/theorems/09bcc255-4420-512b-9e70-815f11b41df3
-- title:
--   Exponents of an inverse dimension
-- statement:
--   Let $B$ be a basis type equipped with a dimension-exponent representation. For a dimension $D$ over $B$ and a basis element $b\in B$, write $e_b(D)$ for its rational-valued exponent at $b$.
--
--   $$
--   e_b(D^{-1})=-e_b(D).
--   $$
--
--   An inverse dimension negates its entire exponent tuple.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Units/Dimension.lean#L131-L133

import Definitions.hex_65.hex_46.Def_Physlib_Units_Dimension
import Definitions.hex_41.hex_66.Def_Physlib_Units_Exponent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Order.Ring.Rat

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# Dimension

In this module we define the type `Dimension` which carries the dimension
of a physical quantity.

A `Dimension B` is parameterised by a *basis* `B` of base dimensions equipped with a
`DimensionBasis` representation. Each representation is additively equivalent to assigning an
`Exponent` to every base dimension `b : B`. The parameterisation is purely in
the dimensional *algebra*: `Dimension B` is a `CommGroup` for every represented basis `B`
(multiplication adds exponents, inversion negates them), so quantities can be typed by
dimensions over any basis. The commutative-group, `Exponent`- and `ℚ`-power structures, decidable
equality (`DecidableEq`), the base vectors `single b`, and the change-of-basis map
`extend` are all generic in `B`.

PhysLib's default basis is `LTMCTDimensionBase` — length, time, mass, charge,
temperature — whose projections and named generators (`L𝓭`, `T𝓭`, …) live in
`Physlib.Units.LTMCTDimensionBase`. It is *charge*-based with five generators, so it
is **not** the SI/ISQ base-quantity set; the ISQ set is `ISQDimensionBase`, and other
systems (Gaussian–CGS, natural units, …) are equally expressible as `Dimension B` for
a suitable basis `B`.

-/

/-!

## Defining dimensions

-/

open Dimension

variable {B : Type} [DimensionBasis B]

theorem Dimension.inv_exponent (d : Dimension B) (b : B) : d⁻¹.exponent b = -d.exponent b := by sorry
