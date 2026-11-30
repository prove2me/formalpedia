-- Prove2me | Theorems.hex_41.hex_a6.Thm_ReciprocityTheory_ChartRestriction_DS_pb_sum_pairs_half
-- name    : ReciprocityTheory.ChartRestriction.DS.pb_sum_pairs_half
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:59:24.50917+00:00
-- url     : https://prove2.me/theorems/41a6a6ba-6913-5bfa-865d-4d016097e2ab
-- title:
--   DS: pb sum pairs half
-- statement:
--   The DS construction uses the pb sum pairs half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarBasicA.lean#L168-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarBasicA.lean#L168-L189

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

theorem ReciprocityTheory.ChartRestriction.DS.pb_sum_pairs_half {f : Fin n → Fin n → ℝ} (hsym : ∀ a b, f a b = f b a) (hd : ∀ a, f a a = 0) :
    ∑ a, ∑ b ∈ univ.filter (fun b => a < b), f a b = (∑ a, ∑ b, f a b) / 2 := by sorry
