-- Prove2me | Theorems.hex_29.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_mul_le_detIdeal_3ee82f110680
-- name    : P2M_GroundTheory_Heights__Heights_mul_le_detIdeal_3ee82f110680
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:53:04.304794+00:00
-- url     : https://prove2.me/theorems/29c304b3-3b51-49f6-8e67-4033f34f2419
-- title:
--   P2 M Ground Theory Heights  Heights mul le det Ideal 3ee82f110680: P2 M Ground Theory Heights  Heights mul le det Ideal 3ee82f110680
-- statement:
--   The P2 M Ground Theory Heights  Heights mul le det Ideal 3ee82f110680 construction uses the P2 M Ground Theory Heights  Heights mul le det Ideal 3ee82f110680 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L85-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L85-L110

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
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
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_mul_le_detIdeal_3ee82f110680 {r : ℕ} (E : Submodule (𝓞 K) (Fin (r + 1) → 𝓞 K)) :
    E.map (LinearMap.proj 0) * detIdeal (E.comap (consZero r)) ≤ detIdeal E := by sorry

alias «GroundTheory».«Heights₂».«Heights».«mul_le_detIdeal» := P2M_GroundTheory_Heights__Heights_mul_le_detIdeal_3ee82f110680
