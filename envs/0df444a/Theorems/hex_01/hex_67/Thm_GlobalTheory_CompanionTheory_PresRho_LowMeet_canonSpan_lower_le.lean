-- Prove2me | Theorems.hex_01.hex_67.Thm_GlobalTheory_CompanionTheory_PresRho_LowMeet_canonSpan_lower_le
-- name    : GlobalTheory.CompanionTheory.PresRho.LowMeet.canonSpan_lower_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:13:39.792306+00:00
-- url     : https://prove2.me/theorems/01677dd1-ae73-55d3-bd84-b48749a4d2dc
-- title:
--   Low Meet: canon Span lower le
-- statement:
--   The Low Meet construction uses the canon Span lower le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowSpanInfIdealLeSquareSpan.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowSpanInfIdealLeSquareSpan.lean#L44-L47

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_27.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowSpanInfIdealLeSquareSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho GlobalTheory.CompanionTheory.PresRho.LowMeet
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresRho.LowMeet.canonSpan_lower_le (lo hi : ℕ) : canonSpan (IsLower (n := n)) lo hi ≤ lowSpan n := by sorry
