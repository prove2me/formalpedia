-- Prove2me | solution 1 for ProbabilityTheory.ae_mem_regularitySet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:35:11.125887+00:00
-- url     : https://prove2.me/submissions/fe22e980-3618-4d70-9c93-9f9d42c51aa4

import Theorems.hex_ad.hex_e0.Thm_ProbabilityTheory_ae_exists_bound_u0027__u0027__p2m_436b1ce98864_BM8fd8dc52
import Theorems.hex_94.hex_b1.Thm_ProbabilityTheory_measure_all_infiniteAlt
import Theorems.hex_82.hex_62.Thm_ProbabilityTheory_regularitySet_anti
import Definitions.hex_cf.hex_07.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModification_F000_BM8fd8dc52

/-
Copyright (c) 2026 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Rohit Manokaran, Rémy Degenne
-/

/-! # Cadlag modification of quasimartingales

We build right-continuous and càdlàg modifications of real quasimartingales.

The construction is done in two steps. First, for a process `X` and an antitone family of events
`R d` on which the paths of `X` along a countable dense set of times have left and right limits
before `d` (`IsRegularityFamily`), we define processes `rightContModifOf R X` and
`cadlagModifOf R X` from the right limits of `X`, and we prove their regularity and measurability
properties. That part applies to processes with values in a normed group.
Then, for a real quasimartingale `X`, the events `regularitySet T X d`, defined with the upcrossings
of `X`, are almost sure and give the modifications `rightContModifReal X` and `cadlagModifReal X`.

See the file `CadlagModificationBanach` for martingales with values in a Banach space. -/


open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

section UniformIntegrableAux

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

end UniformIntegrableAux

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}



variable {X : ι → Ω → ℝ}



variable [OrderBot ι]

theorem solution [IsFiniteMeasure μ] (hX : IsRealQuasimartingale 𝓕 X μ)
    {T : Set ι} (hT : T.Countable) (d : ι) (hdT : d ∈ T) :
    ∀ᵐ ω ∂μ, ω ∈ regularitySet T X d := by
  filter_upwards [measure_all_infiniteAlt hX hT hT, ProbabilityTheory.ae_exists_bound_u0027__u0027__p2m_436b1ce98864_BM8fd8dc52 hX hT d] with ω hω1 hω2
  exact ⟨fun q r hqr ↦ hω1 d hdT q r (mod_cast hqr), hω2⟩
