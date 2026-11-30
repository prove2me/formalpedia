-- Prove2me | Theorems.hex_41.hex_0c.Thm_UpperTheory_hermitian_projection_eq
-- name    : UpperTheory.hermitian_projection_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:31:36.829066+00:00
-- url     : https://prove2.me/theorems/410cdd57-12db-513d-8a69-7dcecfeef5f6
-- title:
--   Upper Theory: hermitian projection eq
-- statement:
--   The Upper Theory construction uses the hermitian projection eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HermitianProjectionEq.lean#L3-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HermitianProjectionEq.lean#L3-L69

import Mathlib
import Definitions.hex_f1.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HermitianProjectionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.hermitian_projection_eq :
    ∀ {S : Type} [CommRing S] {n r : ℕ}
        (g P m : Matrix (Fin n) (Fin n) S) (X Y : Matrix (Fin n) (Fin r) S)
        (B C : Matrix (Fin r) (Fin r) S) (Xd Yd : Matrix (Fin r) (Fin n) S) (d e : Fin r → S),
        Xd * X = 0 → Yd * Y = 0 → Xd * Y = 1 → Yd * X = 1 →
        B.BlockTriangular id → g * X = X * B → Xd * g = C * Xd →
        (∀ i, d i = B i i) → (∀ i, IsUnit (d i)) →
        P = 1 - X * Yd - Y * Xd →
        m = (X * Matrix.diagonal d) * Yd + (Y * Matrix.diagonal e) * Xd + P * g * P →
        IsUnit m.det →
        (∃ B' : Matrix (Fin r) (Fin r) S, B'.BlockTriangular id ∧ (∀ i, B' i i = 1) ∧
            m⁻¹ * g * X = X * B') ∧
          ∀ z : Fin n → S, Xd.mulVec z = 0 →
            ∃ a : Fin r → S, (m⁻¹ * g - 1).mulVec z = X.mulVec a := by sorry
