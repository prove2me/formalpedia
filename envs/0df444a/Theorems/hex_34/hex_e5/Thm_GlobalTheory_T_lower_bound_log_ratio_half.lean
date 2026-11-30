-- Prove2me | Theorems.hex_34.hex_e5.Thm_GlobalTheory_T_lower_bound_log_ratio_half
-- name    : GlobalTheory.T.lower_bound_log_ratio_half
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:58:50.003924+00:00
-- url     : https://prove2.me/theorems/34e5e87e-8802-5c00-a9c0-01f019d645d0
-- title:
--   T: lower bound log ratio half
-- statement:
--   The T construction uses the lower bound log ratio half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundLogRatioHalfStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundLogRatioHalfStatement.lean#L9-L10

import Mathlib
import Definitions.hex_93.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioHalf
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioHalfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lower_bound_log_ratio_half : ∀ C : ℝ, ∃ C' : ℝ, ∀ B t x h : ℝ, 2 ≤ B → 0 < t → t ≤ 1 / 2 → 0 ≤ x → t / 4 * x - C * Real.log (2 + x) - C * Real.log B - C ≤ h → -(C' * Real.log (B / t ^ 2)) ≤ h := by sorry
