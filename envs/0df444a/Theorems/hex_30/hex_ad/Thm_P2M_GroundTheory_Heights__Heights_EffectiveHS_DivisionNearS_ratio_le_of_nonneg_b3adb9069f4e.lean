-- Prove2me | Theorems.hex_30.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ratio_le_of_nonneg_b3adb9069f4e
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ratio_le_of_nonneg_b3adb9069f4e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:18.554108+00:00
-- url     : https://prove2.me/theorems/30ad73da-7dc0-5857-994f-72698ca8a0b2
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S ratio le of nonneg b3adb9069f4e: P2 M Ground Theory Heights  Heights Effective HS Division Near S ratio le of nonneg b3adb9069f4e
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S ratio le of nonneg b3adb9069f4e construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S ratio le of nonneg b3adb9069f4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSDensity.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSDensity.lean#L76-L82

import Mathlib
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Definitions.hex_f3.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ratio_le_of_nonneg_b3adb9069f4e (t S E C : ℝ) (ht : 0 ≤ t + 1) (hE : 0 < E) (hS : 0 < S)
    (hSE : E ≤ C * S) :
    S ^ (-(t + 1)) * E ^ (t + 1) ≤ C ^ (t + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«ratio_le_of_nonneg» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ratio_le_of_nonneg_b3adb9069f4e
