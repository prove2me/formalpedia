-- Prove2me | Theorems.hex_15.hex_e0.Thm_SquareMaximality_ClosedWalk_onePosition_reflectAt_of_le
-- name    : SquareMaximality.ClosedWalk.onePosition_reflectAt_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:20:45.113028+00:00
-- url     : https://prove2.me/theorems/15e09e0c-8789-52a9-8d37-02d273a30e37
-- title:
--   Closed Walk: one Position reflect At of le
-- statement:
--   Reflection leaves every position through the reflection time unchanged.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L47-L53
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L47-L53

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.onePosition_reflectAt_of_le {n σ t : ℕ} (γ : OneWord n) (ht : t ≤ σ) :
    onePosition (reflectAt σ γ) t = onePosition γ t := by sorry
