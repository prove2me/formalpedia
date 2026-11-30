-- Prove2me | Theorems.hex_26.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_coeff_prod_one_add_low
-- name    : ReciprocityTheory.ChartRestriction.DS.coeff_prod_one_add_low
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:30:55.842366+00:00
-- url     : https://prove2.me/theorems/264d5d70-8b32-49a0-acb6-4aaeb2729526
-- title:
--   DS: coeff prod one add low
-- statement:
--   The DS construction uses the coeff prod one add low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LeadingMinorConjDiagonal.lean#L57-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LeadingMinorConjDiagonal.lean#L57-L71

import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ea.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_LeadingMinorConjDiagonal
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
open Polynomial

theorem ReciprocityTheory.ChartRestriction.DS.coeff_prod_one_add_low {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℂ) :
    (∏ s ∈ S, (1 + X * C (v s))).coeff 0 = 1 ∧ (∏ s ∈ S, (1 + X * C (v s))).coeff 1 = ∑ s ∈ S, v s ∧
    2 * (∏ s ∈ S, (1 + X * C (v s))).coeff 2 = (∑ s ∈ S, v s) ^ 2 - ∑ s ∈ S, v s ^ 2 := by sorry
