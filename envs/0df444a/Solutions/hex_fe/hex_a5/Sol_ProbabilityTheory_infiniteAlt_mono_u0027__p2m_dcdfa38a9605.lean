-- Prove2me | solution 1 for ProbabilityTheory.infiniteAlt_mono_u0027__p2m_dcdfa38a9605
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:38:03.653051+00:00
-- url     : https://prove2.me/submissions/a7d16a10-326a-44b7-9b8e-fd3a81f03f63

import Definitions.hex_d8.hex_1a.Def_SourceProof_dcdfa38a9605c361748a4918
import Definitions.hex_ab.hex_22.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F004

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

theorem solution {T : Set ι} {a' b' : ℝ} (h : a ≤ a') (h' : b' ≤ b) :
    infiniteAlt T t X a b ⊆ infiniteAlt T t X a' b' := by
  first
  | exact Prove2MeSourceProof.h_dcdfa38a9605c361748a4918
  | apply Prove2MeSourceProof.h_dcdfa38a9605c361748a4918 <;> assumption
