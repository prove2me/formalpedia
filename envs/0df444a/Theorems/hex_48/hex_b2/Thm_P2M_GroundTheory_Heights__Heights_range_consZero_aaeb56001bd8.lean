-- Prove2me | Theorems.hex_48.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_range_consZero_aaeb56001bd8
-- name    : P2M_GroundTheory_Heights__Heights_range_consZero_aaeb56001bd8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:53:20.828811+00:00
-- url     : https://prove2.me/theorems/48b2437e-f75c-4930-8674-e2a3222e662a
-- title:
--   P2 M Ground Theory Heights  Heights range cons Zero aaeb56001bd8: P2 M Ground Theory Heights  Heights range cons Zero aaeb56001bd8
-- statement:
--   The P2 M Ground Theory Heights  Heights range cons Zero aaeb56001bd8 construction uses the P2 M Ground Theory Heights  Heights range cons Zero aaeb56001bd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L35-L44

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

theorem P2M_GroundTheory_Heights__Heights_range_consZero_aaeb56001bd8 (r : ℕ) :
    LinearMap.range (consZero (K := K) r) = LinearMap.ker (LinearMap.proj 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«range_consZero» := P2M_GroundTheory_Heights__Heights_range_consZero_aaeb56001bd8
