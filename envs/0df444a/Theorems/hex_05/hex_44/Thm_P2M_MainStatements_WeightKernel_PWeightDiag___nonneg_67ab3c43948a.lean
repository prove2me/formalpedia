-- Prove2me | Theorems.hex_05.hex_44.Thm_P2M_MainStatements_WeightKernel_PWeightDiag___nonneg_67ab3c43948a
-- name    : P2M_MainStatements_WeightKernel_PWeightDiag___nonneg_67ab3c43948a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:18:51.193163+00:00
-- url     : https://prove2.me/theorems/054415cf-f6c8-5f04-8262-20cbf4408cf3
-- title:
--   P2 M Main Statements Weight Kernel PWeight Diag   nonneg 67ab3c43948a: P2 M Main Statements Weight Kernel PWeight Diag   nonneg 67ab3c43948a
-- statement:
--   The P2 M Main Statements Weight Kernel PWeight Diag   nonneg 67ab3c43948a construction uses the P2 M Main Statements Weight Kernel PWeight Diag   nonneg 67ab3c43948a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeightDiag.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeightDiag.lean#L17-L17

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

theorem P2M_MainStatements_WeightKernel_PWeightDiag___nonneg_67ab3c43948a (x : ℝ) : 0 ≤ θ x := by sorry

alias «MainStatements».«WeightKernel».«PWeightDiag».«θ_nonneg» := P2M_MainStatements_WeightKernel_PWeightDiag___nonneg_67ab3c43948a
