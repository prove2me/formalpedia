-- Prove2me | Theorems.hex_41.hex_44.Thm_GlobalTheory_CompanionTheory_IwaDecomp_exists_eq_mul_unitary
-- name    : GlobalTheory.CompanionTheory.IwaDecomp.exists_eq_mul_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:36.76506+00:00
-- url     : https://prove2.me/theorems/4144e548-5f1e-5ce8-bd15-ce996264a237
-- title:
--   Iwa Decomp: exists eq mul unitary
-- statement:
--   The Iwa Decomp construction uses the exists eq mul unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIsometryFlagOfEquiv.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIsometryFlagOfEquiv.lean#L151-L154

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsometryFlagOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module PositivityTheory.Rg.BcB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaDecomp
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwaDecomp.exists_eq_mul_unitary (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) (h : W₁ ≤ W₂) (g : GL (Fin n) ℂ) :
    ∃ q k : GL (Fin n) ℂ, g = q * k ∧ thetaR (starRingEnd ℂ) n k = k ∧ img q W₁ = W₁ ∧ img q W₂ = W₂ := by sorry
