-- Prove2me | Theorems.hex_2f.hex_3e.Thm_SquareMaximality_Boundary_faceWalkStartY_span_le
-- name    : SquareMaximality.Boundary.faceWalkStartY_span_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:47.182184+00:00
-- url     : https://prove2.me/theorems/2f3e26e0-7c73-5f3f-9a57-4c6a9e17e40b
-- title:
--   Boundary: face Walk Start Y span le
-- statement:
--   The Boundary construction uses the face Walk Start Y span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L326-L349
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L326-L349

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.faceWalkStartY_span_le {R S : ℕ}
    {z : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z z) :
    faceWalkStartY p + (spanY (wordOfFaceWalk p) + 1) ≤ S := by sorry
