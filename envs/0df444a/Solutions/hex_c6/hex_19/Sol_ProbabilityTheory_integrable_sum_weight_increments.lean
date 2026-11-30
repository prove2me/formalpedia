-- Prove2me | solution 1 for ProbabilityTheory.integrable_sum_weight_increments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:20:30.381055+00:00
-- url     : https://prove2.me/submissions/f2680fc9-6963-47a6-91bd-4b8e1c8365ff

import Definitions.hex_a4.hex_72.Def_SourceProof_ea8303617fd09ecde000e45c
import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52
import Definitions.hex_f1.hex_f7.Def_BrownianMotion_StochasticIntegral_Quasimartingale_Basic_F000_BM8fd8dc52
import Mathlib.Probability.Martingale.Upcrossing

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

section UpcrossingBound

variable {a b : ℝ} {t : ι} {F : Finset ι} {m : ℕ}

end UpcrossingBound

/-! ### Selection of alternating tuples from frequent oscillation -/

section Selection

variable [TopologicalSpace ι] [OrderTopology ι]

variable {T : Set ι} {x d : ι} {a b : ℝ} {ω : Ω}

end Selection

/-! ### Maximal inequality along finite time sets -/



variable {t : ι} {F : Finset ι} {lam : ℝ}

-- todo name

omit [LinearOrder ι] in

theorem solution {g : ι → Ω → ℝ} (hgint : ∀ s, Integrable (g s) μ)
    {n : ℕ} {idx : ℕ → ι} {W : ℕ → Ω → ℝ}
    (hWmeas : ∀ k, k < n → AEStronglyMeasurable (W k) μ)
    (hWb : ∀ k, k < n → ∀ ω, ‖W k ω‖ ≤ 1) :
    Integrable (fun ω ↦ ∑ k ∈ range n, W k ω * (g (idx (k + 1)) ω - g (idx k) ω)) μ := by
  first
  | exact Prove2MeSourceProof.h_ea8303617fd09ecde000e45c
  | apply Prove2MeSourceProof.h_ea8303617fd09ecde000e45c <;> assumption
