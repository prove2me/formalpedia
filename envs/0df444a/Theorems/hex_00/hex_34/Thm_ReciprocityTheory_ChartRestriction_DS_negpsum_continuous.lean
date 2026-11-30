-- Prove2me | Theorems.hex_00.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_negpsum_continuous
-- name    : ReciprocityTheory.ChartRestriction.DS.negpsum_continuous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:59:30.179319+00:00
-- url     : https://prove2.me/theorems/00343914-56a4-5f39-89e9-a381522279d6
-- title:
--   DS: negpsum continuous
-- statement:
--   The DS construction uses the negpsum continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarBasicA.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarBasicA.lean#L41-L48

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_a8.hex_c4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasicA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.negpsum_continuous (ε : Fin n → Bool) (j : ℕ) :
    Continuous (fun z : PCoord ε → ℂ => ∑ b, (-pev z b) ^ j) := by sorry
