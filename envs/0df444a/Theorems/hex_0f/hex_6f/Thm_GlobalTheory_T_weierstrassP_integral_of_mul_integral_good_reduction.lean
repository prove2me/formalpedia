-- Prove2me | Theorems.hex_0f.hex_6f.Thm_GlobalTheory_T_weierstrassP_integral_of_mul_integral_good_reduction
-- name    : GlobalTheory.T.weierstrassP_integral_of_mul_integral_good_reduction
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:05:09.596814+00:00
-- url     : https://prove2.me/theorems/0f6f7fb4-0d5e-4723-8ad2-7d5f3f6180d8
-- title:
--   T: weierstrass P integral of mul integral good reduction
-- statement:
--   The T construction uses the weierstrass P integral of mul integral good reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeierstrassPIntegralOfMulIntegralGoodReductionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeierstrassPIntegralOfMulIntegralGoodReductionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPIntegralOfMulIntegralGoodReduction
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPIntegralOfMulIntegralGoodReductionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weierstrassP_integral_of_mul_integral_good_reduction : ∀ (L : PeriodPair) (l : ℕ) [Fact l.Prime], 5 ≤ l → ∀ (ι : ℂ ≃+* ℂ_[l]), ‖ι L.g₂‖ ≤ 1 → ‖ι L.g₃‖ ≤ 1 → ‖ι L.g₂ ^ 3 - 27 * ι L.g₃ ^ 2‖ = 1 → ∀ (z : ℂ) (N : ℕ), (N : ℂ) * z ∉ L.lattice → ‖ι (L.weierstrassP (N * z))‖ ≤ 1 → ‖ι (L.weierstrassP z)‖ ≤ 1 := by sorry
