-- Prove2me | Theorems.hex_1c.hex_d5.Thm_GlobalTheory_MellinDerivLinear_isMellinDeriv_const_mul
-- name    : GlobalTheory.MellinDerivLinear.isMellinDeriv_const_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:08:37.65724+00:00
-- url     : https://prove2.me/theorems/1cd52050-0432-5238-8672-c96a82091ba4
-- title:
--   Mellin Deriv Linear: is Mellin Deriv const mul
-- statement:
--   The Mellin Deriv Linear construction uses the is Mellin Deriv const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MellinDerivativeLinearComb.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MellinDerivativeLinearComb.lean#L31-L43

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_56.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MellinDerivativeLinearComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
open GlobalTheory GlobalTheory.MellinDerivLinear

theorem GlobalTheory.MellinDerivLinear.isMellinDeriv_const_mul {F : ℝ → ℂ} {T : ℂ} (c : ℂ) (hF : IsMellinDeriv F T) :
    IsMellinDeriv (fun u => c * F u) (c * T) := by sorry
