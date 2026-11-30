-- Prove2me | Theorems.hex_33.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_jac_adK
-- name    : ReciprocityTheory.ChartRestriction.DS.jac_adK
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:27:42.355411+00:00
-- url     : https://prove2.me/theorems/33b2e679-7fa4-5bc5-8221-9a555ccca49a
-- title:
--   DS: jac ad K
-- statement:
--   The DS construction uses the jac ad K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L86-L88

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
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

theorem ReciprocityTheory.ChartRestriction.DS.jac_adK {ε : Fin n → Bool} (k : KG ε) (z : PCoord ε → ℂ) : Jac (adK k z) = Jac z := by sorry
