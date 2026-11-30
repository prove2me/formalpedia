-- Prove2me | Theorems.hex_23.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_CoeffSym_exists_perm_of_letterCount_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym.exists_perm_of_letterCount_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:02:24.101082+00:00
-- url     : https://prove2.me/theorems/23ecf592-4a0a-5a11-9525-967d4d504200
-- title:
--   Coeff Sym: exists perm of letter Count eq
-- statement:
--   The Coeff Sym construction uses the exists perm of letter Count eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SymmetricFormPolynomialCoeff.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SymmetricFormPolynomialCoeff.lean#L33-L38

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SymmetricFormPolynomialCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym
open MvPolynomial Finset
variable {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym.exists_perm_of_letterCount_eq (w w₀ : Fin n → σ) (h : letterCount w = letterCount w₀) :
    ∃ π : Equiv.Perm (Fin n), w₀ ∘ π = w := by sorry
