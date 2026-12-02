-- Prove2me | Theorems.hex_45.hex_89.Thm_SquareMaximality_ClosedWalk_firstHitX_strict_minimal
-- name    : SquareMaximality.ClosedWalk.firstHitX_strict_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:33:29.021987+00:00
-- url     : https://prove2.me/theorems/4589c32a-6f6e-5cbe-8ba4-10d09eadd029
-- title:
--   Closed Walk: first Hit X strict minimal
-- statement:
--   The Closed Walk construction uses the first Hit X strict minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L55-L60
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L55-L60

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.firstHitX_strict_minimal {n : ℕ} (ω : Word n) (k : ℤ)
    (hk : k ∈ visitedX ω) {t : ℕ} (ht : t < firstHitX ω k hk) :
    (position ω t).1 ≠ k := by sorry
