-- Prove2me | Theorems.hex_3c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_pev_card_pos
-- name    : ReciprocityTheory.ChartRestriction.DS.pev_card_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:06:51.536865+00:00
-- url     : https://prove2.me/theorems/3ce107f4-a416-48e1-a8ad-6a75eb046455
-- title:
--   DS: pev card pos
-- statement:
--   The DS construction uses the pev card pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L210-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L210-L212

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

theorem ReciprocityTheory.ChartRestriction.DS.pev_card_pos {ε : Fin n → Bool} (z : PCoord ε → ℂ) :
    (univ.filter (fun a => 0 < pev z a)).card ≤ q0 ε := by sorry
