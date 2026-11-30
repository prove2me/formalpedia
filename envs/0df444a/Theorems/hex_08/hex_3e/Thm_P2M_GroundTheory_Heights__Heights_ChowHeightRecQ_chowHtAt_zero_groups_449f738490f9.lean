-- Prove2me | Theorems.hex_08.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_zero_groups_449f738490f9
-- name    : P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_zero_groups_449f738490f9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:04:42.451654+00:00
-- url     : https://prove2.me/theorems/083eb1e7-47f4-5442-aa11-cf2d6c59e6bd
-- title:
--   P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At zero groups 449f738490f9: P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At zero groups 449f738490f9
-- statement:
--   The P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At zero groups 449f738490f9 construction uses the P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At zero groups 449f738490f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L33-L38

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_zero_groups_449f738490f9 (h : HermNorm n) (δ : ℕ) {g : MvPolynomial (Fin 0 × Fin n) ℚ} (hg : g ≠ 0) :
    chowHtAt h 0 δ g = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowHeightRecQ».«chowHtAt_zero_groups» := P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_zero_groups_449f738490f9
