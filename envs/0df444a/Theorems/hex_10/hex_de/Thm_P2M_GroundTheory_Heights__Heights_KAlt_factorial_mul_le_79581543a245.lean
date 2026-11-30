-- Prove2me | Theorems.hex_10.hex_de.Thm_P2M_GroundTheory_Heights__Heights_KAlt_factorial_mul_le_79581543a245
-- name    : P2M_GroundTheory_Heights__Heights_KAlt_factorial_mul_le_79581543a245
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T03:24:37.580006+00:00
-- url     : https://prove2.me/theorems/10de3ad8-3cca-403d-a214-74e8dc968f95
-- title:
--   P2 M Ground Theory Heights  Heights KAlt factorial mul le 79581543a245: P2 M Ground Theory Heights  Heights KAlt factorial mul le 79581543a245
-- statement:
--   The P2 M Ground Theory Heights  Heights KAlt factorial mul le 79581543a245 construction uses the P2 M Ground Theory Heights  Heights KAlt factorial mul le 79581543a245 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/AltFrob.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/AltFrob.lean#L87-L98

import Mathlib
import Definitions.hex_90.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KernelsRest
import Definitions.hex_46.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_AltFrob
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
open Finset
open GroundTheory.Heights₂.Heights.KAlt

theorem P2M_GroundTheory_Heights__Heights_KAlt_factorial_mul_le_79581543a245 (s c d : ℕ) :
    (s + c).factorial * (c + d).factorial ≤ (s + c + d).factorial * c.factorial := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KAlt».«factorial_mul_le» := P2M_GroundTheory_Heights__Heights_KAlt_factorial_mul_le_79581543a245
