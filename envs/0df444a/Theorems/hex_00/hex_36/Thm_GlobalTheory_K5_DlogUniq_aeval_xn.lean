-- Prove2me | Theorems.hex_00.hex_36.Thm_GlobalTheory_K5_DlogUniq_aeval_xn
-- name    : GlobalTheory.K5.DlogUniq.aeval_xn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:45:36.532515+00:00
-- url     : https://prove2.me/theorems/00368841-2c77-4801-9802-93e7ca01a940
-- title:
--   Dlog Uniq: aeval xn
-- statement:
--   The Dlog Uniq construction uses the aeval xn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivativeCyclotomicMul.lean#L116-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivativeCyclotomicMul.lean#L116-L125

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivativeCyclotomicMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial TrivSqZeroExt
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.DlogUniq
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.K5.DlogUniq.aeval_xn (n : ℕ) (f : (O0 p)[X]) :
    aeval (xn p n) f = Ideal.Quotient.mk (towerIdeal p n) (C f) := by sorry
