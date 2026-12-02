-- Prove2me | Theorems.hex_09.hex_32.Thm_SquareMaximality_ClosedWalk_position_reflectXAt_of_le
-- name    : SquareMaximality.ClosedWalk.position_reflectXAt_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:30:39.025166+00:00
-- url     : https://prove2.me/theorems/0932815b-598e-5d93-abb4-068253970751
-- title:
--   Closed Walk: position reflect XAt of le
-- statement:
--   Reflection leaves positions through the reflection time unchanged.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L75-L83
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L75-L83

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.position_reflectXAt_of_le {n σ t : ℕ} (ω : Word n) (ht : t ≤ σ) :
    position (reflectXAt σ ω) t = position ω t := by sorry
