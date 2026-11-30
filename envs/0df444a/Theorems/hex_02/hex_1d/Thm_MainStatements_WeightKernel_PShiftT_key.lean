-- Prove2me | Theorems.hex_02.hex_1d.Thm_MainStatements_WeightKernel_PShiftT_key
-- name    : MainStatements.WeightKernel.PShiftT.key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:18:07.853611+00:00
-- url     : https://prove2.me/theorems/021d4dbf-1eb0-595a-8240-d052d914f747
-- title:
--   PShift T: key
-- statement:
--   The PShift T construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PShiftT.lean#L14-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PShiftT.lean#L14-L40

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_e7.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PShiftT
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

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
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PShiftT

theorem MainStatements.WeightKernel.PShiftT.key (S : ℂ → ℝ) (hS : ∀ z, 0 < S z) (z w : ℂ) (h : star z * w = 1) :
    star (rho S z) * rho S w = 1 := by sorry
