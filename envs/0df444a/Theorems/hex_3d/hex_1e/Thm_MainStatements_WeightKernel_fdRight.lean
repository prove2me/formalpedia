-- Prove2me | Theorems.hex_3d.hex_1e.Thm_MainStatements_WeightKernel_fdRight
-- name    : MainStatements.WeightKernel.fdRight
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:20:37.728116+00:00
-- url     : https://prove2.me/theorems/3d1e7a1d-df5c-518a-9e69-4fd1e1aa7789
-- title:
--   Weight Kernel: fd Right
-- statement:
--   The Weight Kernel construction uses the fd Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PFdRight.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PFdRight.lean#L12-L21

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_c7.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PFdRight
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

theorem MainStatements.WeightKernel.fdRight : MainStatements.WeightKernel.FDRight := by sorry
