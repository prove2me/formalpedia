-- Prove2me | Theorems.hex_2e.hex_8e.Thm_UpperTheory_V_Ws_blockDet
-- name    : UpperTheory.V.Ws.blockDet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:34:43.745143+00:00
-- url     : https://prove2.me/theorems/2e8e2747-2bf9-5aaf-af22-8d86b5144cfc
-- title:
--   Ws: block Det
-- statement:
--   The Ws construction uses the block Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/BlockDet.lean#L73-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/BlockDet.lean#L73-L154

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_4a.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_BlockDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.blockDet :
    ∀ {R : Type} [CommRing R] [IsDomain R] [CharZero R] (m : Ideal R) [m.IsPrime] (a : Fin 4 → R) (u v S X : M4 R), v * u = 1 →
          (∀ i j, lamW i ≠ lamW j → a i - a j ∉ m) → IsBlock S → (∀ i j, S i j - Matrix.diagonal a i j ∈ m) → IsUp (v * S * u) →
          (∀ i, (v * S * u) i i - a i ∈ m) → IsBlock X → IsUp (v * X * u) →
          (X.submatrix ixA ixA).det = (v * X * u) 0 0 * (v * X * u) 2 2 ∧ (X.submatrix ixB ixB).det = (v * X * u) 1 1 * (v * X * u) 3 3 := by sorry
