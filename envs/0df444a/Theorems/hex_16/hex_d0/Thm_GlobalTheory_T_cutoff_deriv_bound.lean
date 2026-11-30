-- Prove2me | Theorems.hex_16.hex_d0.Thm_GlobalTheory_T_cutoff_deriv_bound
-- name    : GlobalTheory.T.cutoff_deriv_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:55.761676+00:00
-- url     : https://prove2.me/theorems/16d00f1e-400f-462e-9f41-015419dabbb9
-- title:
--   T: cutoff deriv bound
-- statement:
--   The T construction uses the cutoff deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffDerivBoundStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffDerivBoundStatement.lean#L8-L9

import Mathlib
import Definitions.hex_12.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffDerivBound
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_ff.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffDerivBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cutoff_deriv_bound : ∀ χ : ℝ → ℝ, IsCutoff χ → ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y → |deriv χ y| ≤ M ∧ |deriv (deriv χ) y| ≤ M ∧ deriv χ y ^ 2 ≤ M * χ y := by sorry
