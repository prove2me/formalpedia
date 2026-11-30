-- Prove2me | Theorems.hex_3b.hex_13.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_le_logLog_div_07b24063e5d1
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_le_logLog_div_07b24063e5d1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:29:11.761518+00:00
-- url     : https://prove2.me/theorems/3b13951a-5714-5aa4-a3d3-05f6700de537
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit le log Log div 07b24063e5d1: P2 M Ground Theory Heights  Heights Analytic Limit le log Log div 07b24063e5d1
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit le log Log div 07b24063e5d1 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit le log Log div 07b24063e5d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Monotone.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Monotone.lean#L35-L47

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_le_logLog_div_07b24063e5d1 {t ℓ : ℝ} (ht : 0 < t) (hℓdef : ℓ = Real.log t⁻¹) (hℓe : Real.exp 1 ≤ ℓ) :
    t ≤ Real.log ℓ / ℓ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«le_logLog_div» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_le_logLog_div_07b24063e5d1
