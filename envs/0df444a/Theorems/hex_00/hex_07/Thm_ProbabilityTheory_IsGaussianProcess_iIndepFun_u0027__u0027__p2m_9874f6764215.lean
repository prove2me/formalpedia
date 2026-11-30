-- Prove2me | Theorems.hex_00.hex_07.Thm_ProbabilityTheory_IsGaussianProcess_iIndepFun_u0027__u0027__p2m_9874f6764215
-- name    : ProbabilityTheory.IsGaussianProcess.iIndepFun_u0027__u0027__p2m_9874f6764215
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:17:03.089998+00:00
-- url     : https://prove2.me/theorems/00075de8-75a8-42e9-ab12-2f9a939f52b4
-- title:
--   Probability Theory Is Gaussian Process: i Indep Fun
-- statement:
--   The source theorem `ProbabilityTheory.IsGaussianProcess.iIndepFun''` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/GaussianProcess.lean#L36-L43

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

theorem ProbabilityTheory.IsGaussianProcess.iIndepFun_u0027__u0027__p2m_9874f6764215 {S : T → Type*}
    {X : (t : T) → (s : S t) → Ω → ℝ}
    (h : IsGaussianProcess (fun (p : (t : T) × S t) ω ↦ X p.1 p.2 ω) P)
    (hX : ∀ t s, Measurable (X t s))
    (h' : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ (s₁ : S t₁) (s₂ : S t₂), cov[X t₁ s₁, X t₂ s₂; P] = 0) :
    ProbabilityTheory.iIndepFun (fun t ω s ↦ X t s ω) P := by sorry
