-- Prove2me | Theorems.hex_3f.hex_83.Thm_GlobalTheory_ConcaveTwist_hasDerivAt_twEta
-- name    : GlobalTheory.ConcaveTwist.hasDerivAt_twEta
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:32:07.401925+00:00
-- url     : https://prove2.me/theorems/3f83b485-3e51-5526-a1ad-94a6bd5e2f35
-- title:
--   Concave Twist: has Deriv At tw Eta
-- statement:
--   The Concave Twist construction uses the has Deriv At tw Eta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConcaveTwistEtaInequalities.lean#L118-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConcaveTwistEtaInequalities.lean#L118-L123

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConcaveTwistEtaInequalities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.ConcaveTwist

theorem GlobalTheory.ConcaveTwist.hasDerivAt_twEta (T y : ℝ) (h : 0 < 1 + twV T y) :
    HasDerivAt (twEta T) (twEta1 T y) y := by sorry
