-- Prove2me | Theorems.hex_23.hex_03.Thm_GlobalTheory_CompanionTheory_CuspDecay_exists_bound_of_isBigO
-- name    : GlobalTheory.CompanionTheory.CuspDecay.exists_bound_of_isBigO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:25.723077+00:00
-- url     : https://prove2.me/theorems/230351fb-3e61-4a35-9800-eaeea476fca0
-- title:
--   Cusp Decay: exists bound of is Big O
-- statement:
--   The Cusp Decay construction uses the exists bound of is Big O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBoundOfIsBigO.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBoundOfIsBigO.lean#L9-L27

import Mathlib
import Definitions.hex_76.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBoundOfIsBigO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex Filter Asymptotics CongruenceSubgroup ModularFormClass
open scoped Real MatrixGroups Modular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspDecay

theorem GlobalTheory.CompanionTheory.CuspDecay.exists_bound_of_isBigO {a : ℕ → ℂ} {e : ℝ}
    (h : a =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ e) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ e := by sorry
