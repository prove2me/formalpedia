-- Prove2me | Theorems.hex_22.hex_75.Thm_GlobalTheory_T_upperTriangular_mul_eq_mul_upperTriangular_gamma1InterGamma0
-- name    : GlobalTheory.T.upperTriangular_mul_eq_mul_upperTriangular_gamma1InterGamma0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:16:57.157017+00:00
-- url     : https://prove2.me/theorems/22751d6e-8ffb-5b3e-84b5-c4673a7f3013
-- title:
--   T: upper Triangular mul eq mul upper Triangular gamma1 Inter Gamma0
-- statement:
--   The T construction uses the upper Triangular mul eq mul upper Triangular gamma1 Inter Gamma0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UpperTriangularMulEqMulUpperTriangularGamma1InteStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UpperTriangularMulEqMulUpperTriangularGamma1InteStatement.lean#L10-L11

import Mathlib
import Definitions.hex_8b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperTriangularMulEqMulUpperTriangularGamma1Inte
import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_eb.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperTriangularMulEqMulUpperTriangularGamma1InteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups ModularForm
open GlobalTheory.HeckeFamilyMatrices
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.upperTriangular_mul_eq_mul_upperTriangular_gamma1InterGamma0 : ∀ (N l q j : ℕ) (γ : SL(2, ℤ)), q.Prime → ¬ q ∣ N * l → j < q → γ ∈ GlobalTheory.Hk.lev N l → ¬ (q : ℤ) ∣ mat γ 0 0 + j * mat γ 1 0 → ∃ j' < q, ∃ γ' ∈ GlobalTheory.Hk.lev N l, !![(1 : ℤ), (j : ℤ); 0, (q : ℤ)] * mat γ = mat γ' * !![(1 : ℤ), (j' : ℤ); 0, (q : ℤ)] := by sorry
