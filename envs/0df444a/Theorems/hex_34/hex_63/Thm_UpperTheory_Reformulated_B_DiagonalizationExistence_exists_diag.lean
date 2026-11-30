-- Prove2me | Theorems.hex_34.hex_63.Thm_UpperTheory_Reformulated_B_DiagonalizationExistence_exists_diag
-- name    : UpperTheory.Reformulated.B.DiagonalizationExistence.exists_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:14.814907+00:00
-- url     : https://prove2.me/theorems/3463566f-50df-4420-b1e8-986d5705cd41
-- title:
--   Diagonalization Existence: exists diag
-- statement:
--   The Diagonalization Existence construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DiagonalizationExistence.lean#L3-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DiagonalizationExistence.lean#L3-L28

import Mathlib
import Definitions.hex_d8.hex_c1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiagonalizationExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.DiagonalizationExistence.exists_diag :
    ∀ {κ : Type} [inst : Field κ] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) κ) (a : Fin n → κ),
    Function.Injective a →
      M.charpoly = ∏ i : Fin n, (Polynomial.X - (Polynomial.C : κ → Polynomial κ) (a i)) →
        ∃ (P : GL (Fin n) κ),
          M * (↑P : Matrix (Fin n) (Fin n) κ) = (↑P : Matrix (Fin n) (Fin n) κ) * Matrix.diagonal a := by sorry
