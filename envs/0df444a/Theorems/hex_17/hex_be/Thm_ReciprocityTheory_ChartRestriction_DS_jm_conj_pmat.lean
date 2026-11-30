-- Prove2me | Theorems.hex_17.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_jm_conj_pmat
-- name    : ReciprocityTheory.ChartRestriction.DS.jm_conj_pmat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:58:22.692681+00:00
-- url     : https://prove2.me/theorems/17beaf4d-e0ae-5546-a740-7488b2fbe26f
-- title:
--   DS: jm conj pmat
-- statement:
--   The DS construction uses the jm conj pmat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L68-L74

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

theorem ReciprocityTheory.ChartRestriction.DS.jm_conj_pmat {ε : Fin n → Bool} (z : PCoord ε → ℂ) : Jm ε * (pmat z * Jm ε) = -pmat z := by sorry
