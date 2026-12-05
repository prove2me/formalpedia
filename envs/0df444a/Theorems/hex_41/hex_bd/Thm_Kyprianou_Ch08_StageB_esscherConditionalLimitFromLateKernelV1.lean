-- Prove2me | Theorems.hex_41.hex_bd.Thm_Kyprianou_Ch08_StageB_esscherConditionalLimitFromLateKernelV1
-- name    : Kyprianou.Ch08.StageB.esscherConditionalLimitFromLateKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:48:52.028647+00:00
-- url     : https://prove2.me/theorems/41bd629c-b5ac-5160-acdd-6a2197ae49bd
-- title:
--   Conditional Esscher limit from the late upper-passage kernel
-- statement:
--   For the Chapter 8 source process, assume the strict upper clocks are almost surely measurable and that increasing early-complement sets covering the sample space yield the stated discounted random-gap identity. Then the conditional finite-time law given eventual high-level passage tends to the finite-time Esscher law.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_d6.hex_89.Thm_Kyprianou_Ch08_StageB_p2m81_conditional_passage_limit_of_early_bound
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.esscherConditionalLimitFromLateKernelV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (t : ℝ≥0) (A : Set Ω) (hA : NullMeasurableSet A P)
    (L : ℝ → Set Ω) (hL : Monotone L)
    (hLm : ∀ a, NullMeasurableSet (L a) P) (hcover : (⋃ a, L a) = univ)
    (hτ : ∀ a : ℝ, 0 ≤ a → AEMeasurable (tauPlus D.X a) P)
    (hEarly : ∀ a : ℝ, 0 ≤ a → ∀ᵐ ω ∂P,
      ω ∉ L a → tauPlus D.X a ω ≤ (t : WithTop ℝ≥0))
    (hLate : ∀ a : ℝ, 0 ≤ a →
      P ((A ∩ L a) ∩ {ω | tauPlus D.X a ω ≠ ⊤}) =
        ∫⁻ ω in A ∩ L a, ENNReal.ofReal (Real.exp (-(Phi ψ 0 * (a - D.X t ω)))) ∂P) :
    Tendsto (fun a : ℝ =>
      (P (A ∩ {ω | tauPlus D.X a ω ≠ ⊤})).toReal /
        (P {ω | tauPlus D.X a ω ≠ ⊤}).toReal)
      atTop (𝓝 ((esscherFiniteTimeLaw
        (SpectrallyNegativeModel.toData P D) ψ (Phi ψ 0) t) A).toReal) := by sorry
