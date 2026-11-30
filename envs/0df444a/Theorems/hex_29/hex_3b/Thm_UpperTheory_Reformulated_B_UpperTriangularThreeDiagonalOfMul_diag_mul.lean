-- Prove2me | Theorems.hex_29.hex_3b.Thm_UpperTheory_Reformulated_B_UpperTriangularThreeDiagonalOfMul_diag_mul
-- name    : UpperTheory.Reformulated.B.UpperTriangularThreeDiagonalOfMul.diag_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:01.411616+00:00
-- url     : https://prove2.me/theorems/293b96b9-0e48-47ee-960c-f985f608f23e
-- title:
--   Upper Triangular Three Diagonal Of Mul: diag mul
-- statement:
--   The Upper Triangular Three Diagonal Of Mul construction uses the diag mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DiagonalMultiplication.lean#L3-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DiagonalMultiplication.lean#L3-L13

import Mathlib
import Definitions.hex_5b.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiagonalMultiplication
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.UpperTriangularThreeDiagonalOfMul.diag_mul :
    ∀ {R : Type} [inst : CommRing R]
    (X Y : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) R),
    (∀ (i j : Fin (3 : ℕ)), j < i → X i j = (0 : R)) →
      (∀ (i j : Fin (3 : ℕ)), j < i → Y i j = (0 : R)) → ∀ (a : Fin (3 : ℕ)), (X * Y) a a = X a a * Y a a := by sorry
