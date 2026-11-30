-- Prove2me | Theorems.hex_37.hex_f0.Thm_MeasureTheory_Submartingale_setIntegral_sub_setIntegral_le
-- name    : MeasureTheory.Submartingale.setIntegral_sub_setIntegral_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:51:03.829436+00:00
-- url     : https://prove2.me/theorems/37f02861-5845-4623-8f77-42b2ec5fd38b
-- title:
--   Measure Theory Submartingale: set Integral sub set Integral le
-- statement:
--   The source theorem `MeasureTheory.Submartingale.setIntegral_sub_setIntegral_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean#L78-L88

import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Notation

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Real quasimartingales -/


open MeasureTheory
open scoped Function ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ}

/-! ### Almost-sure regularity along countable time sets -/

-- todo: to be superceded by a more general `IsQuasimartingale`

/-! ### Martingales and submartingales are quasimartingales -/

omit [OrderBot ι] in

theorem MeasureTheory.Submartingale.setIntegral_sub_setIntegral_le
    [SigmaFiniteFiltration μ 𝓕] (hX : Submartingale X 𝓕 μ) {s t : ι} (hst : s ≤ t) {B : Set Ω}
    (hB : MeasurableSet[𝓕 s] B) :
    ∫ ω in B, X t ω ∂μ - ∫ ω in B, X s ω ∂μ ≤ μ[X t] - μ[X s] := by sorry
