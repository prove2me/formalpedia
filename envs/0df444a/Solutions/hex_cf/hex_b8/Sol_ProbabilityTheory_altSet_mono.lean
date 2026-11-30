-- Prove2me | solution 1 for ProbabilityTheory.altSet_mono
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:30:44.638057+00:00
-- url     : https://prove2.me/submissions/83a4d06c-f5a8-497f-af32-fbf4a85696b0

import Definitions.hex_72.hex_a4.Def_SourceProof_c125001dbc0d358fce5b6d14
import Definitions.hex_26.hex_06.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F003_BM8fd8dc52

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

theorem solution {F G : Finset ι} (h : F ⊆ G) : altSet X F a b m ⊆ altSet X G a b m := by
  first
  | exact Prove2MeSourceProof.h_c125001dbc0d358fce5b6d14
  | apply Prove2MeSourceProof.h_c125001dbc0d358fce5b6d14 <;> assumption
