-- Prove2me | Theorems.hex_00.hex_f8.Thm_GlobalTheory_psiG_pairing_eq_chG_pairing
-- name    : GlobalTheory.psiG_pairing_eq_chG_pairing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:09:57.616667+00:00
-- url     : https://prove2.me/theorems/00f884d9-bb2e-5047-822b-f8ed343031e5
-- title:
--   Global Theory: psi G pairing eq ch G pairing
-- statement:
--   The Global Theory construction uses the psi G pairing eq ch G pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiGPairingEqChGPairing.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiGPairingEqChGPairing.lean#L10-L27

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLTrivialOrthogonalHyperplStatement
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiGPairingEqChGPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory

theorem GlobalTheory.psiG_pairing_eq_chG_pairing : ∀ (F : Type) [Field F] [Finite F], ∀ (S : F[X] → ℂ) (n : ℕ)
    (Y : GL (Fin n) F → ℂ), IsChar ℂ ℂ Y → HFree Y →
    ∑ᶠ x, psiG S n x * star (Y x) = ∑ᶠ x, chG S n x * star (Y x) := by sorry
