-- Prove2me | Theorems.hex_3d.hex_65.Thm_GlobalTheory_Hk_dia_diag_mul_of_dvd_lowerLeft
-- name    : GlobalTheory.Hk.dia_diag_mul_of_dvd_lowerLeft
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:08:59.964804+00:00
-- url     : https://prove2.me/theorems/3d65ea36-cb43-5d02-825e-e2494f6ab302
-- title:
--   Hk: dia diag mul of dvd lower Left
-- statement:
--   The Hk construction uses the dia diag mul of dvd lower Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondDiagMulEqMulOfDvdLowerLeftGamma1InterGamm.lean#L10-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondDiagMulEqMulOfDvdLowerLeftGamma1InterGamm.lean#L10-L61

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_b2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondDiagMulEqMulOfDvdLowerLeftGamma1InterGamm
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
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.dia_diag_mul_of_dvd_lowerLeft : ∀ (N l q : ℕ) (σ γ : SL(2, ℤ)), q.Prime → ¬ q ∣ N * l → GlobalTheory.Hk.IsDia N l q σ → γ ∈ GlobalTheory.Hk.lev N l → (q : ℤ) ∣ mat γ 1 0 → ∃ γ' ∈ GlobalTheory.Hk.lev N l, mat σ * dg q 1 * mat γ = mat γ' * (mat σ * dg q 1) := by sorry
