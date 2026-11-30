-- Prove2me | Theorems.hex_46.hex_67.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_norm_sq_complex_two_re_im_52e8c26bca29
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_norm_sq_complex_two_re_im_52e8c26bca29
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:51:16.961287+00:00
-- url     : https://prove2.me/theorems/4667fc10-5f12-4204-bb75-0c0b97511855
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles norm sq complex two re im 52e8c26bca29: P2 M Ground Theory Heights  Heights Flag Bundles norm sq complex two re im 52e8c26bca29
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles norm sq complex two re im 52e8c26bca29 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles norm sq complex two re im 52e8c26bca29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBlochOverlap.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBlochOverlap.lean#L17-L21

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_e9.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBlochOverlap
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
open scoped InnerProductSpace ComplexConjugate Matrix

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_norm_sq_complex_two_re_im_52e8c26bca29 (e : EuclideanSpace ℂ (Fin 2)) :
    ‖e‖ ^ 2 = (e 0).re ^ 2 + (e 0).im ^ 2 + (e 1).re ^ 2 + (e 1).im ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«norm_sq_complex_two_re_im» := P2M_GroundTheory_Heights__Heights_FlagBundles_norm_sq_complex_two_re_im_52e8c26bca29
