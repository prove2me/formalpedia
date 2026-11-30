-- Prove2me | Theorems.hex_32.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_CoeffSym_letterCount_comp
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym.letterCount_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:04:59.067483+00:00
-- url     : https://prove2.me/theorems/32132935-4fcd-5624-8470-e1c86cc8a459
-- title:
--   Coeff Sym: letter Count comp
-- statement:
--   The Coeff Sym construction uses the letter Count comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SymmetricFormPolynomialCoeff.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SymmetricFormPolynomialCoeff.lean#L27-L31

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

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym.letterCount_comp (w : Fin n → σ) (π : Equiv.Perm (Fin n)) :
    letterCount (w ∘ π) = letterCount w := by sorry
