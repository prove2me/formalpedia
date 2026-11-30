-- Prove2me | Theorems.hex_23.hex_1f.Thm_MainStatements_WeightKernel_PWeightDiag_single_mul_diag
-- name    : MainStatements.WeightKernel.PWeightDiag.single_mul_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:18:11.246293+00:00
-- url     : https://prove2.me/theorems/231f133c-79b1-5611-b149-df4a6f3e7064
-- title:
--   PWeight Diag: single mul diag
-- statement:
--   The PWeight Diag construction uses the single mul diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeightDiag.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeightDiag.lean#L44-L52

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_29.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PWeightDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate Pointwise
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PWeightDiag

theorem MainStatements.WeightKernel.PWeightDiag.single_mul_diag {n : ℕ} (i : Fin n) (τ : Fin n → ℂ) :
    single i i (1 : ℂ) * diagonal τ = τ i • single i i 1 := by sorry
