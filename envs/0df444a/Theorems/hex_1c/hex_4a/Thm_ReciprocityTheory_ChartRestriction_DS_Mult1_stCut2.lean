-- Prove2me | Theorems.hex_1c.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stCut2
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.stCut2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:56:03.648257+00:00
-- url     : https://prove2.me/theorems/1c4af0cf-4ac4-55a9-81bd-069572ac6fc8
-- title:
--   Mult1: st Cut2
-- statement:
--   The Mult1 construction uses the st Cut2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/CoefficientIntegralPointwise.lean#L24-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/CoefficientIntegralPointwise.lean#L24-L50

import Definitions.hex_f4.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HsInnerSmulRight
import Definitions.hex_37.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HilbertSchmidtContinuousFunctional
import Definitions.hex_f6.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CoefficientIntegralPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 HilbertSchmidtFunctionals

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.stCut2 (h : UnitaryGroupStructuralFacts) : StCut2 := by sorry
