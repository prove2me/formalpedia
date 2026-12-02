-- Prove2me | Theorems.hex_41.hex_44.Thm_SquareMaximality_Dual_primalIncident_iff_isLink
-- name    : SquareMaximality.Dual.primalIncident_iff_isLink
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:28:16.383174+00:00
-- url     : https://prove2.me/theorems/414479c2-4b3a-50d3-b0a2-6b43d539cc5a
-- title:
--   Dual: primal Incident iff is Link
-- statement:
--   The Dual construction uses the primal Incident iff is Link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L38-L63
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L38-L63

import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.primalIncident_iff_isLink
    {r s : ℕ} {p : Fin r × Fin s} {e : RectangleEdge r s} :
    PrimalIncident p e ↔ ∃ q, (rectanglePrimal r s).IsLink e p q := by sorry
