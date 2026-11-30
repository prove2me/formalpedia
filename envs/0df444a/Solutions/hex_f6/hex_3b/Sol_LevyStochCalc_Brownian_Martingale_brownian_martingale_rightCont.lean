-- Prove2me | solution 1 for LevyStochCalc.Brownian.Martingale.brownian_martingale_rightCont
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:36:40.980287+00:00
-- url     : https://prove2.me/submissions/07ce572f-1ab7-4bc9-aa7d-c6e0641de24e

import Definitions.hex_d4.hex_62.Def_SourceProof_4090f5760db323e17cd5fcca

import Definitions.hex_4e.hex_3c.Def_LevyStochCalc_Brownian_MartingaleQuadVar_F000
import Definitions.hex_7c.hex_f9.Def_LevyStochCalc_Brownian_MartingaleQuadVar_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Brownian motion under the right-continuous natural filtration

The martingale property of Brownian motion passes to the right-continuation `ℱ₊` of its natural
filtration `ℱ`, `ℱ₊ t = ⨅ s > t, ℱ s` (no null sets are added), and `ℱ₊` is itself
right-continuous; the passage uses the right `L²`-continuity `𝔼|W_r − W_s|² = r − s → 0` of the
time slices.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian.Martingale

universe u

section RightContinuous
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution     {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (W : LevyStochCalc.Brownian.BrownianMotion P) :
    MeasureTheory.Martingale (fun t : ℝ => W.W t)
      (LevyStochCalc.Brownian.Martingale.naturalFiltration W).rightCont P := by
  first
  | exact Prove2MeSourceProof.h_4090f5760db323e17cd5fcca
  | apply Prove2MeSourceProof.h_4090f5760db323e17cd5fcca <;> assumption

