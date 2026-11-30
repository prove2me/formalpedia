-- Prove2me | Theorems.hex_06.hex_68.Thm_MainStatements_WeightKernel_PSmoothSum_le_infty
-- name    : MainStatements.WeightKernel.PSmoothSum.le_infty
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:18:09.381156+00:00
-- url     : https://prove2.me/theorems/06688e21-5493-5fef-bbff-5fa306540a5f
-- title:
--   PSmooth Sum: le infty
-- statement:
--   The PSmooth Sum construction uses the le infty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PSmoothSum.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PSmoothSum.lean#L10-L10

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_69.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PSmoothSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PSmoothSum

theorem MainStatements.WeightKernel.PSmoothSum.le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by sorry
