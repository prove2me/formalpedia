-- Prove2me | Theorems.hex_35.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_rhoN_sub_nab
-- name    : ReciprocityTheory.ChartRestriction.DS.rhoN_sub_nab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:02:26.214493+00:00
-- url     : https://prove2.me/theorems/35ddd0e9-7b49-582b-a3d5-2531c8874b79
-- title:
--   DS: rho N sub nab
-- statement:
--   The DS construction uses the rho N sub nab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/RhoNSubNab.lean#L17-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/RhoNSubNab.lean#L17-L43

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_87.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Finrank
import Definitions.hex_62.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_RhoNSubNab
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

theorem ReciprocityTheory.ChartRestriction.DS.rhoN_sub_nab (ε : Fin n → Bool) {a b : Fin n} (hab : a < b) (he : ε a = ε b) :
    rhoN ε a - rhoN ε b = (nab ε a b : ℝ) := by sorry
