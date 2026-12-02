-- Prove2me | Theorems.hex_13.hex_aa.Thm_SquareMaximality_Boundary_normalizedWalkPoint_snd_le_spanY
-- name    : SquareMaximality.Boundary.normalizedWalkPoint_snd_le_spanY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:39:32.501735+00:00
-- url     : https://prove2.me/theorems/13aa61e5-7058-51bb-8274-80e11be99d4f
-- title:
--   Boundary: normalized Walk Point snd le span Y
-- statement:
--   The Boundary construction uses the normalized Walk Point snd le span Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L59-L67
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L59-L67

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

theorem SquareMaximality.Boundary.normalizedWalkPoint_snd_le_spanY
    {n : ℕ} (ω : Word n) {p : Point} (hp : p ∈ partialSums ω) :
    (normalizedWalkPoint ω p).2 ≤ spanY ω := by sorry
