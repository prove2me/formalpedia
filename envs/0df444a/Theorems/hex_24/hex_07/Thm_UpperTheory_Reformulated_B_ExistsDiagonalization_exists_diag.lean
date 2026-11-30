-- Prove2me | Theorems.hex_24.hex_07.Thm_UpperTheory_Reformulated_B_ExistsDiagonalization_exists_diag
-- name    : UpperTheory.Reformulated.B.ExistsDiagonalization.exists_diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:20.982644+00:00
-- url     : https://prove2.me/theorems/24079073-b10b-4def-a1ea-9d76905c2fd5
-- title:
--   Exists Diagonalization: exists diag
-- statement:
--   The Exists Diagonalization construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsDiagonalization.lean#L3-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsDiagonalization.lean#L3-L34

import Mathlib
import Definitions.hex_1f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDiagonalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.ExistsDiagonalization.exists_diag :
    ∀ {K : Type} [inst : Field K] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) K) (α : Fin n → K),
    Function.Injective α →
      P.charpoly = ∏ i : Fin n, (Polynomial.X - (Polynomial.C : K → Polynomial K) (α i)) →
        ∃ (V : Matrix (Fin n) (Fin n) K), IsUnit V ∧ P * V = V * Matrix.diagonal α := by sorry
