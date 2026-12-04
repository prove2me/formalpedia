-- Prove2me | Theorems.hex_2a.hex_b1.Thm_GlobalTheory_CompanionTheory_Exhaustion_tsum_exhaust
-- name    : GlobalTheory.CompanionTheory.Exhaustion.tsum_exhaust
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:12:56.633645+00:00
-- url     : https://prove2.me/theorems/2ab1d2a0-7447-520f-a4f9-22cc739c959b
-- title:
--   Exhaustion: tsum exhaust
-- statement:
--   The Exhaustion construction uses the tsum exhaust property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumExhaustionUnramified.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumExhaustionUnramified.lean#L21-L25

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_dd.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumExhaustionUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Exhaustion
open Filter Topology
variable {α E : Type*} [NormedAddCommGroup E]

theorem GlobalTheory.CompanionTheory.Exhaustion.tsum_exhaust [CompleteSpace E] {f : α → E} {C : ℕ → Finset α} (hC : Monotone C)
    (hex : ∀ a, ∃ k, a ∈ C k) {K : ℝ} (hK : ∀ k, ∑ a ∈ C k, ‖f a‖ ≤ K) :
    Summable f ∧ Tendsto (fun k => ∑ a ∈ C k, f a) atTop (𝓝 (∑' a, f a)) := by sorry
