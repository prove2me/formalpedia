-- Prove2me | Theorems.hex_0d.hex_3f.Thm_GroundTheory_PAdicHodge_tendsto_mul_pow_pow_sub_one
-- name    : GroundTheory.PAdicHodge.tendsto_mul_pow_pow_sub_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:47:00.68698+00:00
-- url     : https://prove2.me/theorems/0d3f6ce8-df5b-4496-9625-ad9330db0b0b
-- title:
--   PAdic Hodge: tendsto mul pow pow sub one
-- statement:
--   The PAdic Hodge construction uses the tendsto mul pow pow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L11-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L11-L44

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology

theorem GroundTheory.PAdicHodge.tendsto_mul_pow_pow_sub_one {A θ : ℝ} (hA : 0 ≤ A) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {Q : ℕ}
    (hQ : 2 ≤ Q) : Tendsto (fun k : ℕ => A ^ k * θ ^ (Q ^ k - 1)) atTop (𝓝 0) := by sorry
