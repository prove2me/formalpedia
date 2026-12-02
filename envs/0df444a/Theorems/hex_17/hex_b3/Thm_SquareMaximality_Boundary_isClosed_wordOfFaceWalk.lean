-- Prove2me | Theorems.hex_17.hex_b3.Thm_SquareMaximality_Boundary_isClosed_wordOfFaceWalk
-- name    : SquareMaximality.Boundary.isClosed_wordOfFaceWalk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:44.089154+00:00
-- url     : https://prove2.me/theorems/17b38fc3-ed6e-596a-9c6d-5fce253d8d3c
-- title:
--   Boundary: is Closed word Of Face Walk
-- statement:
--   The Boundary construction uses the is Closed word Of Face Walk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L83-L89
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L83-L89

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.isClosed_wordOfFaceWalk {U : Finset LatticePoint}
    {z : {p // p ∈ U}} (p : (faceGraph U).Walk z z) :
    IsClosed (wordOfFaceWalk p) := by sorry
