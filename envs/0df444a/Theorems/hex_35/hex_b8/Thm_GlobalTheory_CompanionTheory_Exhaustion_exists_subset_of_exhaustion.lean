-- Prove2me | Theorems.hex_35.hex_b8.Thm_GlobalTheory_CompanionTheory_Exhaustion_exists_subset_of_exhaustion
-- name    : GlobalTheory.CompanionTheory.Exhaustion.exists_subset_of_exhaustion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:11:37.38237+00:00
-- url     : https://prove2.me/theorems/35b89b47-dd62-59bd-b651-7d7fa2d83aac
-- title:
--   Exhaustion: exists subset of exhaustion
-- statement:
--   The Exhaustion construction uses the exists subset of exhaustion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumExhaustionUnramified.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumExhaustionUnramified.lean#L10-L12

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

theorem GlobalTheory.CompanionTheory.Exhaustion.exists_subset_of_exhaustion {C : ℕ → Finset α} (hC : Monotone C) (hex : ∀ a, ∃ k, a ∈ C k)
    (s : Finset α) : ∃ k, s ⊆ C k := by sorry
