-- Prove2me | Theorems.hex_13.hex_21.Thm_MeasureTheory_ofReal_condExp_norm_ae_le_eLpNormEssSup
-- name    : MeasureTheory.ofReal_condExp_norm_ae_le_eLpNormEssSup
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:05:17.02916+00:00
-- url     : https://prove2.me/theorems/1321e489-9cc7-446c-b386-ff23f1a3236f
-- title:
--   Measure Theory: of Real cond Exp norm ae le e Lp Norm Ess Sup
-- statement:
--   The source theorem `MeasureTheory.ofReal_condExp_norm_ae_le_eLpNormEssSup` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Jensen.lean#L57-L70

import Definitions.hex_20.hex_9c.Def_BrownianMotion_Auxiliary_ENNReal_F000_BM8fd8dc52
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Jensen's inequality for conditional expectations
-/


open MeasureTheory Filter ENNReal
open scoped NNReal

open MeasureTheory

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {s : Set E} {f : Ω → E} {φ : E → ℝ}

variable [IsFiniteMeasure μ]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem MeasureTheory.ofReal_condExp_norm_ae_le_eLpNormEssSup (hf : AEStronglyMeasurable f μ) :
    ∀ᵐ ω ∂μ, .ofReal (μ[(‖f ·‖)|m] ω) ≤ eLpNormEssSup f μ := by sorry
