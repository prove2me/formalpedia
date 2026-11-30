-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Vac.eventually_mem_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:26:19.994275+00:00
-- url     : https://prove2.me/submissions/baafb0f0-5e52-497d-a02f-8f44834cca79

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BanachHol
import Definitions.hex_58.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacCore
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Vac
variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (hDS : DslopeFam) (Γ : Subgroup G)
  (Λ : Set ((G → ℂ) → ℂ)) (T : (G → ℂ) → G → ℂ) (I1 : G → ℂ) (s₀ : ℂ) (B : Set ℂ) (hB : IsOpen B) (hs : s₀ ∈ B)
  (E : ℂ → G → ℂ) (cz : ℂ → ℂ) (k₀ : ℕ) (d1 : ℂ → ℂ)
include hB hs
namespace PositivityTheory.Rg.Sw.AbsSt.Vac
theorem _root_.solution : ∀ᶠ z in 𝓝[≠] s₀, z ∈ B ∧ z ≠ s₀ := by
  have h1 : ∀ᶠ z in 𝓝[≠] s₀, z ∈ B := nhdsWithin_le_nhds (hB.mem_nhds hs)
  have h2 : ∀ᶠ z in 𝓝[≠] s₀, z ≠ s₀ := self_mem_nhdsWithin
  exact h1.and h2
end PositivityTheory.Rg.Sw.AbsSt.Vac
