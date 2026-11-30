-- Prove2me | Theorems.hex_40.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_exists_centredPrimitive_poly_b6ab7121e300
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_exists_centredPrimitive_poly_b6ab7121e300
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:58.923401+00:00
-- url     : https://prove2.me/theorems/400f651d-c537-48bc-87bc-ad0970879e39
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles exists centred Primitive poly b6ab7121e300: P2 M Ground Theory Heights  Heights Flag Bundles exists centred Primitive poly b6ab7121e300
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles exists centred Primitive poly b6ab7121e300 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles exists centred Primitive poly b6ab7121e300 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/ZonalPairingCalculus.lean#L25-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/ZonalPairingCalculus.lean#L25-L46

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_24.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_ZonalPairingCalculus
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
open Polynomial MeasureTheory Set
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_exists_centredPrimitive_poly_b6ab7121e300 (F : ℝ[X]) :
    ∃ G : ℝ[X], (∀ c, centredPrimitive F c = G.eval c) ∧
      derivative G = F - C (uniformMean F.eval) ∧ G.eval (-1) = 0 ∧ G.eval 1 = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«exists_centredPrimitive_poly» := P2M_GroundTheory_Heights__Heights_FlagBundles_exists_centredPrimitive_poly_b6ab7121e300
