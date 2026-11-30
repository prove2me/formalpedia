-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.SimplePredictable.appendInterval_eval
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:24:50.924036+00:00
-- url     : https://prove2.me/submissions/0527a751-d5b8-4b51-a1be-8da5f4358a3b

import Definitions.hex_ba.hex_0b.Def_SourceProof_3d4df4df753a663d9a385c25

import Definitions.hex_8f.hex_de.Def_LevyStochCalc_Brownian_SimplePredictableRefineAppend_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Zero-extension of a simple predictable to a larger horizon

Appending one interval carrying the coefficient `0`
(`SimplePredictable.appendInterval`) turns a `SimplePredictable Ω T` into a
`SimplePredictable Ω T'` on a larger horizon with the same `eval`, the same
simple integral and the same adaptedness, so that two approximants on different
horizons can be compared on a common endpoint.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution     {T : ℝ} (H : SimplePredictable Ω T) {T' : ℝ}
    (hlt : H.partition (Fin.last H.N) < T') (s : ℝ) (ω : Ω) :
    (H.appendInterval hlt).eval s ω = H.eval s ω := by
  first
  | exact Prove2MeSourceProof.h_3d4df4df753a663d9a385c25
  | apply Prove2MeSourceProof.h_3d4df4df753a663d9a385c25 <;> assumption

