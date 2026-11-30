-- Prove2me | Theorems.hex_42.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_integral_eval_pderiv_snd_8f276291fcf0
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_integral_eval_pderiv_snd_8f276291fcf0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:41:50.940099+00:00
-- url     : https://prove2.me/theorems/42bf103f-c5c3-46d8-957e-9e8b8277af2a
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles integral eval pderiv snd 8f276291fcf0: P2 M Ground Theory Heights  Heights Flag Bundles integral eval pderiv snd 8f276291fcf0
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles integral eval pderiv snd 8f276291fcf0 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles integral eval pderiv snd 8f276291fcf0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L67-L70

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_61.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGHatIdentity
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
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_integral_eval_pderiv_snd_8f276291fcf0 (P : MvPolynomial (Fin 2) ℝ) (s a b : ℝ) :
    ∫ u in a..b, eval ![s, u] (pderiv 1 P) = eval ![s, b] P - eval ![s, a] P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«integral_eval_pderiv_snd» := P2M_GroundTheory_Heights__Heights_FlagBundles_integral_eval_pderiv_snd_8f276291fcf0
