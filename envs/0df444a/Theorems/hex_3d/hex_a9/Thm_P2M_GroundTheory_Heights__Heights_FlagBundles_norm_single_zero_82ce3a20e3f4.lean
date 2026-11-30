-- Prove2me | Theorems.hex_3d.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_norm_single_zero_82ce3a20e3f4
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_norm_single_zero_82ce3a20e3f4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:48:57.092807+00:00
-- url     : https://prove2.me/theorems/3da97372-8ab7-44e0-8b52-75798fa06bd2
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles norm single zero 82ce3a20e3f4: P2 M Ground Theory Heights  Heights Flag Bundles norm single zero 82ce3a20e3f4
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles norm single zero 82ce3a20e3f4 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles norm single zero 82ce3a20e3f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/Statements.lean#L296-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/Statements.lean#L296-L297

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_norm_single_zero_82ce3a20e3f4 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«norm_single_zero» := P2M_GroundTheory_Heights__Heights_FlagBundles_norm_single_zero_82ce3a20e3f4
