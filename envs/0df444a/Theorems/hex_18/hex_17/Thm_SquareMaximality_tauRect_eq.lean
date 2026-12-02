-- Prove2me | Theorems.hex_18.hex_17.Thm_SquareMaximality_tauRect_eq
-- name    : SquareMaximality.tauRect_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:50.560794+00:00
-- url     : https://prove2.me/theorems/18173e50-8962-525c-bc4e-7a8cc130e51e
-- title:
--   Square Maximality: tau Rect eq
-- statement:
--   The Square Maximality construction uses the tau Rect eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Graph.lean#L92-L94
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Graph.lean#L92-L94

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.tauRect_eq (r s : ℕ) :
    tauRect r s = tau (rectangle 0 0 r s) := by sorry
