-- Prove2me | Theorems.hex_05.hex_db.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_hasDerivAt_eval_snd_7a14b63f2fd1
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_hasDerivAt_eval_snd_7a14b63f2fd1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:01:11.211311+00:00
-- url     : https://prove2.me/theorems/05db662b-ff18-4475-93a7-5c422ca14926
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles has Deriv At eval snd 7a14b63f2fd1: P2 M Ground Theory Heights  Heights Flag Bundles has Deriv At eval snd 7a14b63f2fd1
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles has Deriv At eval snd 7a14b63f2fd1 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles has Deriv At eval snd 7a14b63f2fd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L37-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L37-L52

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_hasDerivAt_eval_snd_7a14b63f2fd1 (P : MvPolynomial (Fin 2) ℝ) (s t : ℝ) :
    HasDerivAt (fun u => eval ![s, u] P) (eval ![s, t] (pderiv 1 P)) t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«hasDerivAt_eval_snd» := P2M_GroundTheory_Heights__Heights_FlagBundles_hasDerivAt_eval_snd_7a14b63f2fd1
