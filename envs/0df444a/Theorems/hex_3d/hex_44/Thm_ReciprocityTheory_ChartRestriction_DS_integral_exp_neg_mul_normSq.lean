-- Prove2me | Theorems.hex_3d.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_integral_exp_neg_mul_normSq
-- name    : ReciprocityTheory.ChartRestriction.DS.integral_exp_neg_mul_normSq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:05:24.490791+00:00
-- url     : https://prove2.me/theorems/3d441d97-d031-5f74-a9ec-f94fa8020c06
-- title:
--   DS: integral exp neg mul norm Sq
-- statement:
--   The DS construction uses the integral exp neg mul norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaA.lean#L160-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaA.lean#L160-L178

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_bb.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.integral_exp_neg_mul_normSq {c : ℝ} (hc : 0 < c) :
    ∫ z : ℂ, Real.exp (-c * Complex.normSq z) = Real.pi / c := by sorry
