-- Prove2me | Theorems.hex_2b.hex_e5.Thm_SquareMaximality_ClosedWalk_total_reflectXAt_fst
-- name    : SquareMaximality.ClosedWalk.total_reflectXAt_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:31:01.604131+00:00
-- url     : https://prove2.me/theorems/2be598d2-e717-5c54-9c7c-81fd552e600a
-- title:
--   Closed Walk: total reflect XAt fst
-- statement:
--   Horizontal endpoint after reflection.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L86-L110
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L86-L110

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.total_reflectXAt_fst {n σ : ℕ} (ω : Word n) (hσ : σ ≤ n) :
    (total (reflectXAt σ ω)).1 = 2 * (position ω σ).1 - (total ω).1 := by sorry
