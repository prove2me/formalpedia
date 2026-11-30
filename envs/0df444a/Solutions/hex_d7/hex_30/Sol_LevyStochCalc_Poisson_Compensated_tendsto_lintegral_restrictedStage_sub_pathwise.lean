-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.tendsto_lintegral_restrictedStage_sub_pathwise
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:14:32.007149+00:00
-- url     : https://prove2.me/submissions/6ba562cc-4477-4da5-8438-19076a7e6542

import Definitions.hex_5b.hex_bd.Def_SourceProof_a5a8473806f22ea94816f7db

import Definitions.hex_7e.hex_f1.Def_LevyStochCalc_Poisson_PathwiseIdentity_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The compensated integral of a predictable integrand is pathwise

The compensated integral is an `L²` limit of the integrals of mark-step approximants. For a
predictable integrand carried by a window of finite intensity the approximants can be taken
inside that window, where the reference intensity compensates the counts, so their pathwise forms
converge in mean to the pathwise form of the integrand while their integrals converge in `L²` to
the compensated integral. The two limits therefore agree.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

section Assembly

variable (N : PoissonRandomMeasure P ν) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
  (hℱ : IsPoissonFiltration N ℱ) (φ : Ω → ℝ → E → ℝ)
  (h_meas : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
  (h_progMeas : Probability.MarkedProgressivelyMeasurable ℱ φ)
  (h_sq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
    (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
  {A : Set E} (hA : MeasurableSet A)

include hℱ in

theorem _root_.solution     (hφpred : Probability.MarkedPredictable ℱ ν φ) (hAν : ν A ≠ ⊤)
    (hsupp : ∀ ω s e, e ∉ A → φ ω s e = 0) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n => ∫⁻ ω,
      ‖(restrictedStage N ℱ φ h_meas h_progMeas h_sq hA n).integral N T ω
        - ((∫ q in Set.Ioc (0 : ℝ) T ×ˢ A, φ ω q.1 q.2 ∂(N.N ω))
          - ∫ q in Set.Ioc (0 : ℝ) T ×ˢ A, φ ω q.1 q.2 ∂(referenceIntensity ν))‖ₑ ∂P)
      atTop (𝓝 0) := by
  first
  | exact Prove2MeSourceProof.h_a5a8473806f22ea94816f7db
  | apply Prove2MeSourceProof.h_a5a8473806f22ea94816f7db <;> assumption

