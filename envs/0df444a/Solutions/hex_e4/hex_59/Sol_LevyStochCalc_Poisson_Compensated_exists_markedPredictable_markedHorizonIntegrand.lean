-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.exists_markedPredictable_markedHorizonIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:05:21.382787+00:00
-- url     : https://prove2.me/submissions/9b551a8b-a080-4157-8422-029fbc3a10ec

import Definitions.hex_97.hex_09.Def_SourceProof_a8da103e0afd15e51015e74e

import Definitions.hex_64.hex_8e.Def_LevyStochCalc_Poisson_PredictableIntegrand_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Admissible marked integrands have predictable versions

An admissible marked integrand agrees almost everywhere with a predictable process; cutting that
process to the horizon keeps it predictable — the horizon strip is a countable union of windows
of finite mark measure — and makes it admissible, and the two compensated integrals agree almost
surely because the energy of their difference vanishes.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

open LevyStochCalc.Probability

theorem _root_.solution     (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
    (hℱ : LevyStochCalc.Poisson.IsPoissonFiltration N ℱ) {T : ℝ} (hT : 0 < T)
    (G : MarkedHorizonIntegrand P ν ℱ T) :
    ∃ G' : MarkedHorizonIntegrand P ν ℱ T, MarkedPredictable ℱ ν G'.toFun ∧
      G'.integral N hℱ =ᵐ[P] G.integral N hℱ := by
  first
  | exact Prove2MeSourceProof.h_a8da103e0afd15e51015e74e
  | apply Prove2MeSourceProof.h_a8da103e0afd15e51015e74e <;> assumption

