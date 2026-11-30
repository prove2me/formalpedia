-- Prove2me | Theorems.hex_06.hex_82.Thm_ReciprocityTheory_ChartRestriction_DS_intMuCD_measurable_pM
-- name    : ReciprocityTheory.ChartRestriction.DS.intMuCD_measurable_pM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:07:03.281628+00:00
-- url     : https://prove2.me/theorems/068299a9-ce4b-5818-94ba-947c41f0fa5f
-- title:
--   DS: int Mu CD measurable p M
-- statement:
--   The DS construction uses the int Mu CD measurable p M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/IntMuCD.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/IntMuCD.lean#L31-L32

import Definitions.hex_31.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasic
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.intMuCD_measurable_pM (ε : Fin n → Bool) : Measurable (intMuCD_pM ε) := by sorry
