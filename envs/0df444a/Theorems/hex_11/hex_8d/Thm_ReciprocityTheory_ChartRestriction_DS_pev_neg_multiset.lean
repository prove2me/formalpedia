-- Prove2me | Theorems.hex_11.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_pev_neg_multiset
-- name    : ReciprocityTheory.ChartRestriction.DS.pev_neg_multiset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:59:26.534877+00:00
-- url     : https://prove2.me/theorems/118d85dc-329d-567a-9d94-15f07f5bc69f
-- title:
--   DS: pev neg multiset
-- statement:
--   The DS construction uses the pev neg multiset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L102-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L102-L119

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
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

theorem ReciprocityTheory.ChartRestriction.DS.pev_neg_multiset {ε : Fin n → Bool} (z : PCoord ε → ℂ) :
    Multiset.map (fun a => -pev z a) univ.val = Multiset.map (pev z) univ.val := by sorry
