-- Prove2me | Theorems.hex_0d.hex_dc.Thm_SquareMaximality_Boundary_normalizedWalkPoint_fst_le_spanX
-- name    : SquareMaximality.Boundary.normalizedWalkPoint_fst_le_spanX
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:39:32.526172+00:00
-- url     : https://prove2.me/theorems/0ddcc9e1-df87-542c-ae75-f713b0a45862
-- title:
--   Boundary: normalized Walk Point fst le span X
-- statement:
--   The Boundary construction uses the normalized Walk Point fst le span X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L49-L57
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L49-L57

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_eb.hex_55.Def_SquareMaximality_ClosedWalk_All
import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open ClosedWalk

theorem SquareMaximality.Boundary.normalizedWalkPoint_fst_le_spanX
    {n : ℕ} (ω : Word n) {p : Point} (hp : p ∈ partialSums ω) :
    (normalizedWalkPoint ω p).1 ≤ spanX ω := by sorry
