-- Prove2me | Theorems.hex_0a.hex_ee.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_HPol_inG_of_entry__fca3cb674b39
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_HPol_inG_of_entry__fca3cb674b39
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:09.248965+00:00
-- url     : https://prove2.me/theorems/0aee2768-2aae-5e3f-ac0b-17449b61b335
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS HPol in G of entry  fca3cb674b39: P2 M Reciprocity Theory Chart Restriction DS HPol in G of entry  fca3cb674b39
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS HPol in G of entry  fca3cb674b39 construction uses the P2 M Reciprocity Theory Chart Restriction DS HPol in G of entry  fca3cb674b39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/HaarPolA.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/HaarPolA.lean#L115-L119

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_5b.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_HaarPolA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HPol
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_HPol_inG_of_entry__fca3cb674b39 {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j, star (Y j i) * sg ε j + sg ε i * Y i j = 0) : inG ε Y := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«HPol».«inG_of_entry'» := P2M_ReciprocityTheory_ChartRestriction_DS_HPol_inG_of_entry__fca3cb674b39
