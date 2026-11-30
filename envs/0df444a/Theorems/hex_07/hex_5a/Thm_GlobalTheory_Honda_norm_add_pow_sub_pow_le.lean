-- Prove2me | Theorems.hex_07.hex_5a.Thm_GlobalTheory_Honda_norm_add_pow_sub_pow_le
-- name    : GlobalTheory.Honda.norm_add_pow_sub_pow_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:21:09.279802+00:00
-- url     : https://prove2.me/theorems/075a5b97-1f35-419a-8906-96da746d5f62
-- title:
--   Honda: norm add pow sub pow le
-- statement:
--   The Honda construction uses the norm add pow sub pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PowPrimePowSubFrobeniusTwistNormLe.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PowPrimePowSubFrobeniusTwistNormLe.lean#L10-L19

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_d6.hex_77.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_MemSpanOfNormLe
import Definitions.hex_74.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PowPrimePowSubFrobeniusTwistNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.Honda.norm_add_pow_sub_pow_le (c e : K) {r : ℝ} (hc : ‖c‖ ≤ 1) (hce : ‖c + e‖ ≤ 1) (he : ‖e‖ ≤ r)
    (n : ℕ) : ‖(c + e) ^ n - c ^ n‖ ≤ r := by sorry
