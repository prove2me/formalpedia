-- Prove2me | Theorems.hex_26.hex_8e.Thm_P2M_GlobalTheory_CompanionTheory_EisRk1_weakFEPair_norm____le_87242b20429a
-- name    : P2M_GlobalTheory_CompanionTheory_EisRk1_weakFEPair_norm____le_87242b20429a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:31.701916+00:00
-- url     : https://prove2.me/theorems/268e10b0-2642-5917-a773-11e042acf38d
-- title:
--   P2 M Global Theory Companion Theory Eis Rk1 weak FEPair norm    le 87242b20429a: P2 M Global Theory Companion Theory Eis Rk1 weak FEPair norm    le 87242b20429a
-- statement:
--   The P2 M Global Theory Companion Theory Eis Rk1 weak FEPair norm    le 87242b20429a construction uses the P2 M Global Theory Companion Theory Eis Rk1 weak FEPair norm    le 87242b20429a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalEquationPairEntirePartBound.lean#L8-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalEquationPairEntirePartBound.lean#L8-L86

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_2c.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalEquationPairEntirePartBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1
open MeasureTheory Set Filter Topology

theorem P2M_GlobalTheory_CompanionTheory_EisRk1_weakFEPair_norm____le_87242b20429a (P : WeakFEPair ℂ) {r M : ℝ}
    (hf : ∀ x : ℝ, 1 ≤ x → ‖P.f x - P.f₀‖ ≤ M * x ^ (-r))
    (hg : ∀ x : ℝ, 1 ≤ x → ‖P.g x - P.g₀‖ ≤ M * x ^ (-r))
    (s : ℂ) (hs₁ : s.re < r) (hs₂ : P.k - s.re < r) :
    ‖P.Λ₀ s‖ ≤ M / (r - s.re) + ‖P.ε‖ * M / (r - (P.k - s.re)) := by sorry

alias «GlobalTheory».«CompanionTheory».«EisRk1».«weakFEPair_norm_Λ₀_le» := P2M_GlobalTheory_CompanionTheory_EisRk1_weakFEPair_norm____le_87242b20429a
