-- Prove2me | solution 1 for GlobalTheory.SemiHaar.fd_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:55:53.90773+00:00
-- url     : https://prove2.me/submissions/04457b5f-8215-4ff0-9066-f00b6a871221

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_eb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasIsMulLeftInvariant
import Definitions.hex_ac.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasFiniteOnCompactsAndOpenPos
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Function GlobalTheory.MixPer
open scoped Pointwise NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiHaar
variable {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
  [SecondCountableTopology N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
omit [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
namespace GlobalTheory.SemiHaar
theorem _root_.solution (Γ : Subgroup N) [Countable Γ] {K : Set N} (hK : IsCompact K) (hcov : ∀ g, ∃ γ ∈ Γ, γ * g ∈ K)
    (ν : Measure N) [ν.IsHaarMeasure] {𝓝 : Set N} (h𝓝 : IsFundamentalDomain Γ 𝓝 ν) : ν 𝓝 ≠ ⊤ := by
  have hsub : 𝓝 ⊆ ⋃ γ : Γ, ((γ • K) ∩ 𝓝) := by
    intro g hg
    obtain ⟨γ, hγ, hk⟩ := hcov g
    exact Set.mem_iUnion.2 ⟨(⟨γ, hγ⟩ : Γ)⁻¹, ⟨_, hk, inv_mul_cancel_left γ g⟩, hg⟩
  refine ne_of_lt ?_
  calc ν 𝓝 ≤ ν (⋃ γ : Γ, ((γ • K) ∩ 𝓝)) := measure_mono hsub
    _ ≤ ∑' γ : Γ, ν ((γ • K) ∩ 𝓝) := measure_iUnion_le _
    _ = ν K := (h𝓝.measure_eq_tsum K).symm
    _ < ⊤ := hK.measure_lt_top
end GlobalTheory.SemiHaar
