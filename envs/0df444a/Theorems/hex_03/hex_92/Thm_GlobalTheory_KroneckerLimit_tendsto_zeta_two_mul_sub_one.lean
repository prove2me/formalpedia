-- Prove2me | Theorems.hex_03.hex_92.Thm_GlobalTheory_KroneckerLimit_tendsto_zeta_two_mul_sub_one
-- name    : GlobalTheory.KroneckerLimit.tendsto_zeta_two_mul_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T17:55:15.52666+00:00
-- url     : https://prove2.me/theorems/03927531-9b9b-4f20-9caa-a20aa2c91eb0
-- title:
--   Kronecker Limit: tendsto zeta two mul sub one
-- statement:
--   The Kronecker Limit construction uses the tendsto zeta two mul sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/TendstoRealEisensteinSubPole.lean#L133-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/TendstoRealEisensteinSubPole.lean#L133-L160

import Mathlib
import Definitions.hex_de.hex_70.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_SummableAndAbsTsumSubIntegralLe
import Definitions.hex_ea.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_TendstoRealEisensteinSubPole
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Set
open scoped Real
open GlobalTheory GlobalTheory.KroneckerLimit

theorem GlobalTheory.KroneckerLimit.tendsto_zeta_two_mul_sub_one :
    Tendsto (fun s : ℝ => (∑' n : ℕ, (n + 1 : ℝ) ^ (1 - 2 * s)) - 1 / (2 * (s - 1))) (𝓝[>] 1)
      (𝓝 Real.eulerMascheroniConstant) := by sorry
