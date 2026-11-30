-- Prove2me | Theorems.hex_40.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_polarInv_Jm_pmat
-- name    : ReciprocityTheory.ChartRestriction.DS.polarInv_Jm_pmat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:16:31.92487+00:00
-- url     : https://prove2.me/theorems/40ef2235-f558-55cb-a354-ea6691b83d23
-- title:
--   DS: polar Inv Jm pmat
-- statement:
--   The DS construction uses the polar Inv Jm pmat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarInv.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarInv.lean#L21-L31

import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
import Definitions.hex_3a.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarInv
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

theorem ReciprocityTheory.ChartRestriction.DS.polarInv_Jm_pmat {ε : Fin n → Bool} (z : PCoord ε → ℂ) : Jm ε * pmat z * Jm ε = -pmat z := by sorry
