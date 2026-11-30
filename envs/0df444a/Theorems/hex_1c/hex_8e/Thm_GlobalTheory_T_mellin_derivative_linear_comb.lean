-- Prove2me | Theorems.hex_1c.hex_8e.Thm_GlobalTheory_T_mellin_derivative_linear_comb
-- name    : GlobalTheory.T.mellin_derivative_linear_comb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:18:54.313644+00:00
-- url     : https://prove2.me/theorems/1c8ec059-71d5-5892-a004-9119c81089d1
-- title:
--   T: mellin derivative linear comb
-- statement:
--   The T construction uses the mellin derivative linear comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MellinDerivativeLinearCombStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MellinDerivativeLinearCombStatement.lean#L10-L11

import Mathlib
import Definitions.hex_56.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MellinDerivativeLinearComb
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_80.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MellinDerivativeLinearCombStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mellin_derivative_linear_comb : ∀ {ι : Type} (s : Finset ι) (c : ι → ℂ) (F : ι → ℝ → ℂ) (T : ι → ℂ), (∀ i ∈ s, IsMellinDeriv (F i) (T i)) → IsMellinDeriv (fun u => ∑ i ∈ s, c i * F i u) (∑ i ∈ s, c i * T i) := by sorry
