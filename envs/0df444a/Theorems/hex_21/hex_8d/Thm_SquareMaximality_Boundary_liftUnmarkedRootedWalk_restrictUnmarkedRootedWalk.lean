-- Prove2me | Theorems.hex_21.hex_8d.Thm_SquareMaximality_Boundary_liftUnmarkedRootedWalk_restrictUnmarkedRootedWalk
-- name    : SquareMaximality.Boundary.liftUnmarkedRootedWalk_restrictUnmarkedRootedWalk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:08.199806+00:00
-- url     : https://prove2.me/theorems/218d40b3-a008-5aa4-b44f-6aca3b087e2b
-- title:
--   Boundary: lift Unmarked Rooted Walk restrict Unmarked Rooted Walk
-- statement:
--   The Boundary construction uses the lift Unmarked Rooted Walk restrict Unmarked Rooted Walk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L853-L865
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L853-L865

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.liftUnmarkedRootedWalk_restrictUnmarkedRootedWalk {R S n : ℕ}
    {V : Finset LatticePoint} (a : AllUnmarkedFaceWalks R S V n) :
    liftUnmarkedRootedWalk (restrictUnmarkedRootedWalk a) = a := by sorry
