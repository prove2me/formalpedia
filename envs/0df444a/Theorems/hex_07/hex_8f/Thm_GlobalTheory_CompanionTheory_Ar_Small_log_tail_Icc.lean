-- Prove2me | Theorems.hex_07.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_Small_log_tail_Icc
-- name    : GlobalTheory.CompanionTheory.Ar.Small.log_tail_Icc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:18:30.35006+00:00
-- url     : https://prove2.me/theorems/078fb8e1-b871-40e7-984e-bfcccf10879d
-- title:
--   Small: log tail Icc
-- statement:
--   The Small construction uses the log tail Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumLogDivNSqLeTwo.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumLogDivNSqLeTwo.lean#L31-L45

import Mathlib
import Definitions.hex_5f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogDivNSqLeTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small

theorem GlobalTheory.CompanionTheory.Ar.Small.log_tail_Icc (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      2 - (Real.log N + 2) / N := by sorry
