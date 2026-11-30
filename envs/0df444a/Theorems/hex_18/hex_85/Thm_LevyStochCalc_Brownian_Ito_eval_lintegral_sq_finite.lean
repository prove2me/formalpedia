-- Prove2me | Theorems.hex_18.hex_85.Thm_LevyStochCalc_Brownian_Ito_eval_lintegral_sq_finite
-- name    : LevyStochCalc.Brownian.Ito.eval_lintegral_sq_finite
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-20T18:04:43.128912+00:00
-- url     : https://prove2.me/theorems/1885774b-66de-49b7-a29c-6534bb5a1abe
-- title:
--   eval lintegral sq finite
-- statement:
--   The source theorem `LevyStochCalc.Brownian.Ito.eval_lintegral_sq_finite` is extracted from `LevyStochCalc.Brownian.ItoL2CompletionConvergence`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_d9.hex_83.Def_LevyStochCalc_Brownian_ItoL2CompletionConvergence_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Brownian Itô integral: `L¹`/`L²` convergence and adapted approximation

Transfer of the martingale property along `L¹`-limits, criteria for `L¹`
convergence of squares from `L²` bounds, the endpoint `L²` bound for differences of
simple integrals, and the existence of an adapted `SimplePredictable` integrand
within a prescribed `L²([0, T] × Ω)` tolerance of a progressively measurable
square-integrable integrand, together with the norm and increment identities they
use.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.LevyStochCalc.Brownian.Ito.eval_lintegral_sq_finite
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {T' : ℝ} (H : SimplePredictable Ω T') (T : ℝ) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖H.eval s ω‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by sorry
