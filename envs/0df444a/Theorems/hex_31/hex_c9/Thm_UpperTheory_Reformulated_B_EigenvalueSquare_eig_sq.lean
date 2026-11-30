-- Prove2me | Theorems.hex_31.hex_c9.Thm_UpperTheory_Reformulated_B_EigenvalueSquare_eig_sq
-- name    : UpperTheory.Reformulated.B.EigenvalueSquare.eig_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:35.689724+00:00
-- url     : https://prove2.me/theorems/31c98705-9ebe-4378-b662-5707f44c62c8
-- title:
--   Eigenvalue Square: eig sq
-- statement:
--   The Eigenvalue Square construction uses the eig sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/EigenvalueSquare.lean#L3-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/EigenvalueSquare.lean#L3-L26

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EigenvalueSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.EigenvalueSquare.eig_sq :
    ∀ {A : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) ℂ},
    Star.star A * A = (1 : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) ℂ) →
      ∀ (r : ℝ), Polynomial.eval (↑r : ℂ) A.charpoly = (0 : ℂ) → r ^ (2 : ℕ) = (1 : ℝ) := by sorry
