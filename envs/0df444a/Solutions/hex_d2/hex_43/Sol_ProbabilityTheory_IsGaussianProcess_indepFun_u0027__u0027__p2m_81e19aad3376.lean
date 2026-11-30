-- Prove2me | solution 1 for ProbabilityTheory.IsGaussianProcess.indepFun_u0027__u0027__p2m_81e19aad3376
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:20:54.508121+00:00
-- url     : https://prove2.me/submissions/05ee20e3-dee9-4d10-a082-0dde35b6ca5a

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-
Copyright (c) 2025 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!
# Gaussian processes

-/


open MeasureTheory InnerProductSpace Finset
open scoped ENNReal NNReal RealInnerProductSpace

open ProbabilityTheory

variable {S T Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : T → Ω → E}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [SecondCountableTopology E]

theorem solution {X : S → Ω → ℝ} {Y : T → Ω → ℝ}
    (h : IsGaussianProcess (Sum.elim X Y) P) (hX : ∀ s, Measurable (X s))
    (hY : ∀ t, Measurable (Y t)) (h' : ∀ s t, cov[X s, Y t; P] = 0) :
    IndepFun (fun ω s ↦ X s ω) (fun ω t ↦ Y t ω) P :=
  h.indepFun_of_covariance_inner (fun _ ↦ (hX _).aemeasurable) (fun _ ↦ (hY _).aemeasurable)
    fun _ _ _ _ ↦ by
    simp [mul_comm, covariance_const_mul_left, covariance_const_mul_right, h']
