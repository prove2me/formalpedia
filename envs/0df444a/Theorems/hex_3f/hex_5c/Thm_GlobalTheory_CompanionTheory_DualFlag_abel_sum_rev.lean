-- Prove2me | Theorems.hex_3f.hex_5c.Thm_GlobalTheory_CompanionTheory_DualFlag_abel_sum_rev
-- name    : GlobalTheory.CompanionTheory.DualFlag.abel_sum_rev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:51:07.305498+00:00
-- url     : https://prove2.me/theorems/3f5c40eb-b123-5541-a2a3-724d2fe6cb32
-- title:
--   Dual Flag: abel sum rev
-- statement:
--   The Dual Flag construction uses the abel sum rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CentralizerCmFieldInvolution.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CentralizerCmFieldInvolution.lean#L8-L26

import Mathlib
import Definitions.hex_fe.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CentralizerCmFieldInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualFlag

theorem GlobalTheory.CompanionTheory.DualFlag.abel_sum_rev : ∀ (n : ℕ) (b : Fin (n + 1) → ℝ) (e : Fin (n + 2) → ℝ), e 0 = 0 →
    (∑ i : Fin (n + 1), b i * (e i.rev.succ - e i.rev.castSucc)) =
      (∑ i : Fin n, (b i.castSucc - b i.succ) * (-e i.rev.succ.castSucc)) +
        b 0 * e (Fin.last (n + 1)) := by sorry
