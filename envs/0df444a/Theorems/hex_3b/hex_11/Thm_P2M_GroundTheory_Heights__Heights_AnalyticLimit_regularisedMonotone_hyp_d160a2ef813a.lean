-- Prove2me | Theorems.hex_3b.hex_11.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_regularisedMonotone_hyp_d160a2ef813a
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_regularisedMonotone_hyp_d160a2ef813a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:57:44.080185+00:00
-- url     : https://prove2.me/theorems/3b11f85e-b551-424d-9ee0-9f009d9cc8fc
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit regularised Monotone hyp d160a2ef813a: P2 M Ground Theory Heights  Heights Analytic Limit regularised Monotone hyp d160a2ef813a
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit regularised Monotone hyp d160a2ef813a construction uses the P2 M Ground Theory Heights  Heights Analytic Limit regularised Monotone hyp d160a2ef813a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Monotone.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Monotone.lean#L31-L33

import Mathlib
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_d9.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPolyMaxLowerBound
import Definitions.hex_ab.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncPsh
import Definitions.hex_e9.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncTransfer
import Definitions.hex_31.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Monotone
import Theorems.hex_cb.hex_f7.Thm_P2M_ReciprocityTheory_AnForm_A_polyMax_le__638c0d78514a
import Theorems.hex_14.hex_f0.Thm_P2M_ReciprocityTheory_AnForm_A_polyMax_mono__555a93f5b347
import Theorems.hex_a3.hex_d9.Thm_ReciprocityTheory_AnForm_A_le_polyMax
import Theorems.hex_a0.hex_8f.Thm_ReciprocityTheory_AnForm_A_mollify_thm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Metric Filter Topology
open ReciprocityTheory.AnForm.A (Mollifier polyMax molli mollify_thm polyMax_le' polyMax_mono' le_polyMax
  limsupExt)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.Regular
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_regularisedMonotone_hyp_d160a2ef813a : CompactSpace Unit ∧ T2Space Unit ∧ Nonempty (Mollifier 0) ∧
    pointReg.IsCutoffFamily (fun _ _ => 0) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«regularisedMonotone_hyp» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_regularisedMonotone_hyp_d160a2ef813a
