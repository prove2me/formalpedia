-- Prove2me | Theorems.hex_24.hex_cc.Thm_GlobalTheory_CompanionTheory_MajSum_exists_int_of_den_eq_one
-- name    : GlobalTheory.CompanionTheory.MajSum.exists_int_of_den_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:24:30.154549+00:00
-- url     : https://prove2.me/theorems/24cc4b36-0951-54fd-a918-3e2eae8346b0
-- title:
--   Maj Sum: exists int of den eq one
-- statement:
--   The Maj Sum construction uses the exists int of den eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeWeightThree.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeWeightThree.lean#L71-L76

import Mathlib
import Definitions.hex_d6.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeWeightThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajSum

theorem GlobalTheory.CompanionTheory.MajSum.exists_int_of_den_eq_one {M : ℕ} (hM : 0 < M) {q : ℚ} (h : ((M : ℚ) * q).den = 1) :
    ∃ m : ℤ, (m : ℚ) / M = q := by sorry
