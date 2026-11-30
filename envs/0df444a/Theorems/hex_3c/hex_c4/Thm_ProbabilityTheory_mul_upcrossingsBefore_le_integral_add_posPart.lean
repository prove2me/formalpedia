-- Prove2me | Theorems.hex_3c.hex_c4.Thm_ProbabilityTheory_mul_upcrossingsBefore_le_integral_add_posPart
-- name    : ProbabilityTheory.mul_upcrossingsBefore_le_integral_add_posPart
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:03:40.193922+00:00
-- url     : https://prove2.me/theorems/3cc427ce-4e83-4915-aea6-a72fb8c73f86
-- title:
--   Probability Theory: mul upcrossings Before le integral add pos Part
-- statement:
--   The source theorem `ProbabilityTheory.mul_upcrossingsBefore_le_integral_add_posPart` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L170-L189

import Definitions.hex_f9.hex_df.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F002_BM8fd8dc52
import Definitions.hex_37.hex_50.Def_SourceProof_a5192821cf55d6ffddf3ace8

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran, Rémy Degenne
-/

/-! # Maximal inequality for real quasimartingales -/


open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {i : ι}

section Bridge

variable {F : Finset ι} {t : ι} {k l : ℕ}

end Bridge

/-! ### Upcrossing and alternation bounds along finite time sets -/



variable {a b : ℝ} {t : ι} {F : Finset ι} {m : ℕ}

theorem ProbabilityTheory.mul_upcrossingsBefore_le_integral_add_posPart [OrderBot ι]
    (hX : StronglyAdapted 𝓕 X) (hab : a < b) (hF : ∀ s ∈ F, s ≤ t) (ω : Ω) :
    letI f : ℕ → Ω → ℝ := fun k ω ↦ X (finIdx F t k) ω
    haveI hadapt : StronglyAdapted (𝓕.indexComap (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF)) f :=
      fun j ↦ hX (finIdx F t j)
    letI S := elemPredSetOfSeq (W := upcrossingStrat a b f #F) (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF) #F fun k _ ↦
      (hadapt.upcrossingStrat k).measurable
    (b - a) * (upcrossingsBefore a b f #F ω : ℝ)
      ≤ (S.indicator (1 : ℝ) ● X) t ω + (a - X t ω)⁺ := by sorry
