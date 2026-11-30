-- Prove2me | Theorems.hex_35.hex_c8.Thm_GlobalTheory_PsCo_Pc1_adBas_add_smul
-- name    : GlobalTheory.PsCo.Pc1.adBas_add_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:16:50.286481+00:00
-- url     : https://prove2.me/theorems/35c89bc4-4a9d-5b83-9e63-08ada3417735
-- title:
--   Pc1: ad Bas add smul
-- statement:
--   The Pc1 construction uses the ad Bas add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugationDerivCutoffPolynomialMemUnitarySpan.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugationDerivCutoffPolynomialMemUnitarySpan.lean#L50-L57

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_c5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationDerivCutoffPolynomialMemUnitarySpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1

theorem GlobalTheory.PsCo.Pc1.adBas_add_smul {n : ℕ} (ε : Fin n → Bool) (A B : Mat n) (c : ℂ) (H : ℝ → ℝ)
    (P : GlobalTheory.PsCo.Pc1.Poly n) :
    adBas ε (A + c • B) H P = adBas ε A H P + c • adBas ε B H P := by sorry
