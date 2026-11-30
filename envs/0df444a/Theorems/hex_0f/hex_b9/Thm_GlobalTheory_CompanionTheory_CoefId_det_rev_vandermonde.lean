-- Prove2me | Theorems.hex_0f.hex_b9.Thm_GlobalTheory_CompanionTheory_CoefId_det_rev_vandermonde
-- name    : GlobalTheory.CompanionTheory.CoefId.det_rev_vandermonde
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:32.583765+00:00
-- url     : https://prove2.me/theorems/0fb92a7f-5a5f-51a2-b4b8-5ecc38f87d88
-- title:
--   Coef Id: det rev vandermonde
-- statement:
--   The Coef Id construction uses the det rev vandermonde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VandermondeSquares.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VandermondeSquares.lean#L16-L25

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_f4.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VandermondeSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId

theorem GlobalTheory.CompanionTheory.CoefId.det_rev_vandermonde {n : ℕ} (v : Fin n → ℂ) :
    (Matrix.of fun i j : Fin n => v i ^ (n - 1 - (j : ℕ))).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : ℂ) *
        ∏ p ∈ prs n, (v p.2 - v p.1) := by sorry
