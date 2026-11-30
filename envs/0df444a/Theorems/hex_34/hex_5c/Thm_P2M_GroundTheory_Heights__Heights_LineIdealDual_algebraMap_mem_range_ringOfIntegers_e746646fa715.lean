-- Prove2me | Theorems.hex_34.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_LineIdealDual_algebraMap_mem_range_ringOfIntegers_e746646fa715
-- name    : P2M_GroundTheory_Heights__Heights_LineIdealDual_algebraMap_mem_range_ringOfIntegers_e746646fa715
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:03:46.240174+00:00
-- url     : https://prove2.me/theorems/345c4f38-08df-44d0-bc7f-e631caa8f1d3
-- title:
--   P2 M Ground Theory Heights  Heights Line Ideal Dual algebra Map mem range ring Of Integers e746646fa715: P2 M Ground Theory Heights  Heights Line Ideal Dual algebra Map mem range ring Of Integers e746
-- statement:
--   The P2 M Ground Theory Heights  Heights Line Ideal Dual algebra Map mem range ring Of Integers e746646fa715 construction uses the P2 M Ground Theory Heights  Heights Line Ideal Dual algebra Map mem range ring Of Integers e746646fa715 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/PLineIdealDual.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/PLineIdealDual.lean#L14-L16

import Mathlib
import Definitions.hex_48.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_StatementsPointHeight
import Definitions.hex_e7.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_LinearFormEqZeroOfIntegers
import Definitions.hex_a3.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PLineIdealDual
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
open NumberField Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.LineIdealDual

theorem P2M_GroundTheory_Heights__Heights_LineIdealDual_algebraMap_mem_range_ringOfIntegers_e746646fa715 {K K' : Type*} [Field K] [Field K'] [Algebra K K'] (y : 𝓞 K) :
    algebraMap K K' (algebraMap (𝓞 K) K y) ∈ Set.range (algebraMap (𝓞 K') K') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LineIdealDual».«algebraMap_mem_range_ringOfIntegers» := P2M_GroundTheory_Heights__Heights_LineIdealDual_algebraMap_mem_range_ringOfIntegers_e746646fa715
