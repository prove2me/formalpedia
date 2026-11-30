-- Prove2me | Theorems.hex_42.hex_60.Thm_GlobalTheory_T_qExpansionCoeff_heckeTOperator_gamma1InterGamma0
-- name    : GlobalTheory.T.qExpansionCoeff_heckeTOperator_gamma1InterGamma0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:43:40.003693+00:00
-- url     : https://prove2.me/theorems/4260b821-0449-5b3b-88a3-8d360234dbf6
-- title:
--   T: q Expansion Coeff hecke TOperator gamma1 Inter Gamma0
-- statement:
--   The T construction uses the q Expansion Coeff hecke TOperator gamma1 Inter Gamma0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionCoeffHeckeTOperatorGamma1InterGamma0Statement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionCoeffHeckeTOperatorGamma1InterGamma0Statement.lean#L7-L8

import Mathlib
import Definitions.hex_cb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionCoeffHeckeTOperatorGamma1InterGamma0
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_20.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionCoeffHeckeTOperatorGamma1InterGamma0Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.qExpansionCoeff_heckeTOperator_gamma1InterGamma0 : ∀ (N l q : ℕ) (k : ℤ) (σ : SL(2, ℤ)), 0 < N → q.Prime → ¬ q ∣ N * l → GlobalTheory.Hk.IsDia N l q σ → ∀ (f : ModularForm (GlobalTheory.Hk.lev N l) k) (n : ℕ), GlobalTheory.Hk.coef (GlobalTheory.Hk.heckeT k q σ ⇑f) n = GlobalTheory.Hk.coef ⇑f (q * n) + (q : ℂ) ^ (k - 1) * (if q ∣ n then GlobalTheory.Hk.coef (GlobalTheory.Hk.dia k σ ⇑f) (n / q) else 0) := by sorry
