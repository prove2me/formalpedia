-- Prove2me | Theorems.hex_2c.hex_4a.Thm_GlobalTheory_T_periodic_nonneg_integral_pos
-- name    : GlobalTheory.T.periodic_nonneg_integral_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:32:58.503998+00:00
-- url     : https://prove2.me/theorems/2c4aef91-c240-4a67-9be2-9c36ec7d1625
-- title:
--   T: periodic nonneg integral pos
-- statement:
--   The T construction uses the periodic nonneg integral pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicNonnegIntegralPosStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicNonnegIntegralPosStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicNonnegIntegralPos
import Mathlib
import Definitions.hex_37.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicNonnegIntegralPosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.periodic_nonneg_integral_pos : ∀ (ι : Type) [Fintype ι] (f : (ι → ℝ) → ℝ), Continuous f → (∀ x, 0 ≤ f x) → (∀ (x : ι → ℝ) (n : ι → ℤ), f (x + fun i => (n i : ℝ)) = f x) → (∃ x, f x ≠ 0) → 0 < ∫ x in Icc (0 : ι → ℝ) 1, f x := by sorry
