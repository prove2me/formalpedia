-- Prove2me | Theorems.hex_27.hex_ff.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_lam_limit
-- name    : PositivityTheory.Rg.Sw.AbsSt.Vac.lam_limit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:17:04.108295+00:00
-- url     : https://prove2.me/theorems/27ff3570-0966-569b-8afd-fb736bb6b847
-- title:
--   Vac: lam limit
-- statement:
--   The Vac construction uses the lam limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/VacCore.lean#L49-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/VacCore.lean#L49-L73

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BanachHol
import Definitions.hex_58.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacCore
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

theorem PositivityTheory.Rg.Sw.AbsSt.Vac.lam_limit {j : ℕ} (hj : j ≤ k₀) (hP : PJ Γ T s₀ B E cz j) (l : (G → ℂ) → ℂ)
    (hlin : ∀ (a : ℂ) (F F' : G → ℂ), Continuous F → Continuous F' → (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) →
      (∀ γ ∈ Γ, ∀ g, F' (γ * g) = F' g) → l (a • F + F') = a * l F + l F')
    (hcont : ContinuousAt (fun z => l (ehat E s₀ j z)) s₀) (hd1 : ContinuousAt d1 s₀)
    (hloc : ∃ H : ℂ → ℂ, ContinuousAt H s₀ ∧ H s₀ = l I1 ∧ ∀ᶠ z in 𝓝[≠] s₀, l (E z) = (z - s₀) ^ k₀ * d1 z * H z) :
    l (ehat E s₀ j s₀) = (0 : ℂ) ^ (k₀ - j) * d1 s₀ * l I1 := by sorry
