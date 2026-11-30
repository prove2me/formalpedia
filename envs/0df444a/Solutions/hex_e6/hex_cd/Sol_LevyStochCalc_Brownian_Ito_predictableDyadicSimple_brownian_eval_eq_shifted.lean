-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.predictableDyadicSimple_brownian_eval_eq_shifted
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:28:32.714134+00:00
-- url     : https://prove2.me/submissions/f1171738-7bd2-455d-b8a4-9f100d57964c

import Definitions.hex_7e.hex_57.Def_SourceProof_002a923f0aea54a69dd78500

import Definitions.hex_31.hex_ec.Def_LevyStochCalc_Brownian_ItoDensityShiftedAverages_F000
import Definitions.hex_ab.hex_76.Def_LevyStochCalc_Brownian_ItoDensityShiftedAverages_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Left-shifted dyadic averages and cell-average identities

The left-shifted dyadic cell averages, which on the interval `(t_{i-1}, t_i]` take the
average over the previous cell and are therefore adapted, the simple predictable process
they define, and the identification of a cell average with an average of the integrand
over a closed ball, through the dyadic index of a time `s ∈ (0, T]`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
-- `open Classical` is avoided at file scope; explicit decidability is used.

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

-- `omit` the unused `[MeasurableSpace Ω]` section variable.

-- `omit` the unused `[MeasurableSpace Ω]` section variable.

theorem _root_.solution     {T : ℝ} (hT : 0 < T)
    (g : Ω → ℝ → ℝ) (h_meas : Measurable (Function.uncurry g))
    (M : ℝ) (h_bound : ∀ ω s, |g ω s| ≤ M)
    (n : ℕ) (s : ℝ) (hs : 0 < s ∧ s ≤ T) (ω : Ω) :
    (predictableDyadicSimple_brownian hT g h_meas M h_bound n).eval s ω =
      dyadicAvg_shifted_brownian (T := T) g n (dyadicIndex n T hT s hs) ω := by
  first
  | exact Prove2MeSourceProof.h_002a923f0aea54a69dd78500
  | apply Prove2MeSourceProof.h_002a923f0aea54a69dd78500 <;> assumption

