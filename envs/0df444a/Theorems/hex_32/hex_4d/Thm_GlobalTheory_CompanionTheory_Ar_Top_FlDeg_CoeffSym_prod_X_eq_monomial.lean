-- Prove2me | Theorems.hex_32.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_CoeffSym_prod_X_eq_monomial
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym.prod_X_eq_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:05:57.483275+00:00
-- url     : https://prove2.me/theorems/324d9b27-42ce-59bb-820a-e460d791d5d4
-- title:
--   Coeff Sym: prod X eq monomial
-- statement:
--   The Coeff Sym construction uses the prod X eq monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SymmetricFormPolynomialCoeff.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SymmetricFormPolynomialCoeff.lean#L18-L25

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

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym.prod_X_eq_monomial (w : Fin n → σ) :
    (∏ j, (X (w j) : MvPolynomial σ ℝ)) = monomial (letterCount w) 1 := by sorry
