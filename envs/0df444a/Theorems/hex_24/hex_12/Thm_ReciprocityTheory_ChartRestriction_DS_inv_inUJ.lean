-- Prove2me | Theorems.hex_24.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_inv_inUJ
-- name    : ReciprocityTheory.ChartRestriction.DS.inv_inUJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:51:05.525929+00:00
-- url     : https://prove2.me/theorems/2412692a-e9c7-55c0-9920-459d457a278b
-- title:
--   DS: inv in UJ
-- statement:
--   The DS construction uses the inv in UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CorePInvInUJ.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CorePInvInUJ.lean#L14-L36

import Definitions.hex_06.hex_49.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacAll
import Definitions.hex_15.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CorePInvInUJ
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

theorem ReciprocityTheory.ChartRestriction.DS.inv_inUJ {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    inUJ ε (Jm ε * gᴴ * Jm ε) ∧ (Jm ε * gᴴ * Jm ε) * g = 1 ∧ g * (Jm ε * gᴴ * Jm ε) = 1 := by sorry
