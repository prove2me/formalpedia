-- Prove2me | Theorems.hex_00.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_finitePlace_le_one_of_isIntegral_d4e9a5bfeb9b
-- name    : P2M_GroundTheory_Heights__Heights_finitePlace_le_one_of_isIntegral_d4e9a5bfeb9b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:56:15.554288+00:00
-- url     : https://prove2.me/theorems/000baa60-2bce-4f01-96db-679f3dcd81f0
-- title:
--   P2 M Ground Theory Heights  Heights finite Place le one of is Integral d4e9a5bfeb9b: P2 M Ground Theory Heights  Heights finite Place le one of is Integral d4e9a5bfeb9b
-- statement:
--   The P2 M Ground Theory Heights  Heights finite Place le one of is Integral d4e9a5bfeb9b construction uses the P2 M Ground Theory Heights  Heights finite Place le one of is Integral d4e9a5bfeb9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseHeight.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseHeight.lean#L13-L18

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_23.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseHeight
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
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_finitePlace_le_one_of_isIntegral_d4e9a5bfeb9b {K : Type*} [Field K] [NumberField K] (v : FinitePlace K)
    {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«finitePlace_le_one_of_isIntegral» := P2M_GroundTheory_Heights__Heights_finitePlace_le_one_of_isIntegral_d4e9a5bfeb9b
