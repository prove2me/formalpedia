-- Prove2me | Theorems.hex_01.hex_01.Thm_P2M_GroundTheory_Heights__Heights_detIdeal_le_mul_d27bb24d5555
-- name    : P2M_GroundTheory_Heights__Heights_detIdeal_le_mul_d27bb24d5555
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:55:50.79111+00:00
-- url     : https://prove2.me/theorems/010145d1-7858-5b62-882d-dc039e13bf5c
-- title:
--   P2 M Ground Theory Heights  Heights det Ideal le mul d27bb24d5555: P2 M Ground Theory Heights  Heights det Ideal le mul d27bb24d5555
-- statement:
--   The P2 M Ground Theory Heights  Heights det Ideal le mul d27bb24d5555 construction uses the P2 M Ground Theory Heights  Heights det Ideal le mul d27bb24d5555 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L112-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L112-L223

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

theorem P2M_GroundTheory_Heights__Heights_detIdeal_le_mul_d27bb24d5555 {r : ℕ} (E : Submodule (𝓞 K) (Fin (r + 1) → 𝓞 K)) :
    detIdeal E ≤ E.map (LinearMap.proj 0) * detIdeal (E.comap (consZero r)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«detIdeal_le_mul» := P2M_GroundTheory_Heights__Heights_detIdeal_le_mul_d27bb24d5555
