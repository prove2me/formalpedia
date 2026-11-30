-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_combineBM
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:20:09.246723+00:00
-- url     : https://prove2.me/submissions/5f9b423b-a01b-4f5b-833e-14f73475dea8

import Definitions.hex_aa.hex_e5.Def_SourceProof_d5966497ad5bdb51775a8311

import Definitions.hex_f0.hex_bf.Def_LevyStochCalc_Brownian_ItoL2CompletionMaster_F002
import Definitions.hex_06.hex_31.Def_LevyStochCalc_Brownian_LinearCombination_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Linearity of the Itô integral in the driver

The elementary integral of a simple integrand against a linear combination of Brownian motions is
the corresponding combination of the elementary integrals, and both sides of the resulting
identity are `L²`-limits along the same approximating sequence, so the identity passes to the
`L²` Itô integral.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

theorem _root_.solution (W : Multidim.MultidimBrownianMotion P d)
    {c : Fin d → ℝ} (hc : ∑ i, c i ^ 2 = 1)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
    (hℱB : IsBrownianFiltration (Multidim.MultidimBrownianMotion.combineBM W hc) ℱ)
    (hℱi : ∀ i, IsBrownianFiltration (W.W i) ℱ)
    (H : Ω → ℝ → ℝ) (hm : Measurable (Function.uncurry H))
    (hp : Probability.ProgressivelyMeasurable ℱ H)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    stochasticIntegralBrownian (Multidim.MultidimBrownianMotion.combineBM W hc) ℱ hℱB H hm hp hq t
      =ᵐ[P] fun ω => ∑ i, c i
        * stochasticIntegralBrownian (W.W i) ℱ (hℱi i) H hm hp hq t ω := by
  first
  | exact Prove2MeSourceProof.h_d5966497ad5bdb51775a8311
  | apply Prove2MeSourceProof.h_d5966497ad5bdb51775a8311 <;> assumption

