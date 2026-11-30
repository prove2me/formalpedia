-- Prove2me | Theorems.hex_28.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_dpbE_P
-- name    : ReciprocityTheory.ChartRestriction.DS.dpbE_P
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:56:36.88993+00:00
-- url     : https://prove2.me/theorems/28a50acf-cef2-52aa-b614-00d1478b1dcf
-- title:
--   DS: dpb E P
-- statement:
--   The DS construction uses the dpb E P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPbC.lean#L59-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPbC.lean#L59-L81

import Definitions.hex_cf.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbA
import Definitions.hex_52.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbB
import Definitions.hex_29.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.dpbE_P {ε : Fin n → Bool} (W : Matrix (Fin n) (Fin n) ℂ) :
    dpbE ε (dpbP ε W) = (1 / 4 : ℝ) • (W + Wᴴ - Jm ε * W * Jm ε - (Jm ε * W * Jm ε)ᴴ) := by sorry
