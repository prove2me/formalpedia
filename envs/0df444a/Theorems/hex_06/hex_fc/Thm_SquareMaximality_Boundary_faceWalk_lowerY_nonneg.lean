-- Prove2me | Theorems.hex_06.hex_fc.Thm_SquareMaximality_Boundary_faceWalk_lowerY_nonneg
-- name    : SquareMaximality.Boundary.faceWalk_lowerY_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:04.01532+00:00
-- url     : https://prove2.me/theorems/06fce8fd-3da7-582a-9714-a0d3ddf03ef5
-- title:
--   Boundary: face Walk lower Y nonneg
-- statement:
--   The Boundary construction uses the face Walk lower Y nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L291-L299
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L291-L299

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.faceWalk_lowerY_nonneg {R S : ℕ}
    {z : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z z) :
    0 ≤ (z.1.2 : ℤ) + walkMinY (wordOfFaceWalk p) := by sorry
