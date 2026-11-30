-- Prove2me | solution 1 for LevyStochCalc.Driver.strictMono_gridOf
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:29:45.78787+00:00
-- url     : https://prove2.me/submissions/f3486e19-ddb7-42d7-a4af-ddfb522c0a6e

import Definitions.hex_05.hex_da.Def_SourceProof_fa28f33c204968e110957a33

import Definitions.hex_74.hex_55.Def_LevyStochCalc_Driver_GermIndep_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The germ field of a Lévy driver

`Driver/ValueSigma.lean` gives the independence of `ℱ₊ 0` from the driver's data along a strictly
increasing grid of positive times. An arbitrary finite family of positive times is put in that
form by sorting it (`gridOf`), which turns the statement into one about arbitrary finite tuples.
Independence then passes to the supremum over finite subfamilies of the generators of `ℱ T`
(`indep_iSup_of_finset`), the two generators outside reach — Brownian values at non-positive times
and the part of a region in negative time — being almost surely constant and so dropping out.

## Main statements

* `LevyDriver.indep_valueTuple` — `ℱ₊ 0` against an arbitrary finite tuple of the driver's data.
* `LevyDriver.indep_rightCont_zero_filtration` — `ℱ₊ 0` against `ℱ T` for every `T > 0`.
* `LevyDriver.isTrivialSigma_rightCont_zero` — Blumenthal's 0-1 law itself.
* `LevyDriver.condExp_rightCont_nonpos` — the conditional expectation on `ℱ₊ s`, `s ≤ 0`, is the
  mean.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LevyStochCalc.Driver

universe u v w

theorem _root_.solution (T : Finset ℝ) (hT : T.Nonempty) : StrictMono (gridOf T hT) := by
  first
  | exact Prove2MeSourceProof.h_fa28f33c204968e110957a33
  | apply Prove2MeSourceProof.h_fa28f33c204968e110957a33 <;> assumption

