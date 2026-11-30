-- Prove2me | Theorems.hex_41.hex_12.Thm_P2M_GlobalTheory_CompanionTheory_EisRk1Cont_weakFEPair_continuous____5206a67ddde5
-- name    : P2M_GlobalTheory_CompanionTheory_EisRk1Cont_weakFEPair_continuous____5206a67ddde5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:01:22.526551+00:00
-- url     : https://prove2.me/theorems/41127356-391e-43f6-8d0c-072cc846880b
-- title:
--   P2 M Global Theory Companion Theory Eis Rk1 Cont weak FEPair continuous    5206a67ddde5: P2 M Global Theory Companion Theory Eis Rk1 Cont weak FEPair continuous    5206a67ddde5
-- statement:
--   The P2 M Global Theory Companion Theory Eis Rk1 Cont weak FEPair continuous    5206a67ddde5 construction uses the P2 M Global Theory Companion Theory Eis Rk1 Cont weak FEPair continuous    5206a67ddde5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSetIntegralIoiOne.lean#L202-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSetIntegralIoiOne.lean#L202-L232

import Mathlib
import Definitions.hex_c7.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSetIntegralIoiOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1Cont

theorem P2M_GlobalTheory_CompanionTheory_EisRk1Cont_weakFEPair_continuous____5206a67ddde5 {X : Type*} [TopologicalSpace X] (P : X → WeakFEPair ℂ) (k : ℝ)
    (hk : ∀ p, (P p).k = k) (ε : ℂ) (hε : ∀ p, (P p).ε = ε)
    (hf : ContinuousOn (fun q : X × ℝ ↦ (P q.1).f q.2) (Set.univ ×ˢ Set.Ioi 0))
    (hg : ContinuousOn (fun q : X × ℝ ↦ (P q.1).g q.2) (Set.univ ×ˢ Set.Ioi 0))
    (hf₀ : Continuous fun p ↦ (P p).f₀) (hg₀ : Continuous fun p ↦ (P p).g₀)
    (hbd : ∀ p₀ : X, ∀ r : ℝ, ∃ U ∈ 𝓝 p₀, ∃ M : ℝ, ∀ p ∈ U, ∀ x : ℝ, 1 ≤ x →
      ‖(P p).f x - (P p).f₀‖ ≤ M * x ^ (-r) ∧ ‖(P p).g x - (P p).g₀‖ ≤ M * x ^ (-r)) :
    Continuous fun q : ℂ × X ↦ (P q.2).Λ₀ q.1 := by sorry

alias «GlobalTheory».«CompanionTheory».«EisRk1Cont».«weakFEPair_continuous_Λ₀» := P2M_GlobalTheory_CompanionTheory_EisRk1Cont_weakFEPair_continuous____5206a67ddde5
