-- Prove2me | Theorems.hex_14.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_jall_adK_inv
-- name    : ReciprocityTheory.ChartRestriction.DS.jall_adK_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:41:39.06903+00:00
-- url     : https://prove2.me/theorems/14155f49-ad18-5756-b51c-46b8c244dfa2
-- title:
--   DS: jall ad K inv
-- statement:
--   The DS construction uses the jall ad K inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacAll.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacAll.lean#L37-L44

import Definitions.hex_36.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBase
import Definitions.hex_06.hex_49.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacAll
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem ReciprocityTheory.ChartRestriction.DS.jall_adK_inv {ε : Fin n → Bool} (k : KG ε) (z : PCoord ε → ℂ) : adK k⁻¹ (adK k z) = z := by sorry
