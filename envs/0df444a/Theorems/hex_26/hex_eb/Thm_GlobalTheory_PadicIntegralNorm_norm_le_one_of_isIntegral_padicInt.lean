-- Prove2me | Theorems.hex_26.hex_eb.Thm_GlobalTheory_PadicIntegralNorm_norm_le_one_of_isIntegral_padicInt
-- name    : GlobalTheory.PadicIntegralNorm.norm_le_one_of_isIntegral_padicInt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:34:09.042438+00:00
-- url     : https://prove2.me/theorems/26eb5537-3c24-5460-be7c-65accfced70e
-- title:
--   Padic Integral Norm: norm le one of is Integral padic Int
-- statement:
--   The Padic Integral Norm construction uses the norm le one of is Integral padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegralPadicInt.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegralPadicInt.lean#L34-L38

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_5a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralPadicInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PadicIntegralNorm

theorem GlobalTheory.PadicIntegralNorm.norm_le_one_of_isIntegral_padicInt {l : ℕ} [inst : Fact (Nat.Prime l)] (x : Formalism.ConjugateSelfDual.Qbar l)
    (hx : IsIntegral ℤ_[l] x) : ‖x‖ ≤ (1 : ℝ) := by sorry
