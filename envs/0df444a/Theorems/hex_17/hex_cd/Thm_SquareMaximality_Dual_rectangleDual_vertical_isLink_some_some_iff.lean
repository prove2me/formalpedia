-- Prove2me | Theorems.hex_17.hex_cd.Thm_SquareMaximality_Dual_rectangleDual_vertical_isLink_some_some_iff
-- name    : SquareMaximality.Dual.rectangleDual_vertical_isLink_some_some_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:36.758519+00:00
-- url     : https://prove2.me/theorems/17cd03f3-c42c-5472-aec0-3626c8bef451
-- title:
--   Dual: rectangle Dual vertical is Link some some iff
-- statement:
--   Coordinate classification of a vertical dual label between two bounded
--   faces.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L147-L205
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L147-L205

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph

theorem SquareMaximality.Dual.rectangleDual_vertical_isLink_some_some_iff
    {r s : ℕ} (e : VerticalEdge r s) (f g : BoundedFace r s) :
    (rectangleDual r s).IsLink (.vertical e) (some f) (some g) ↔
      (e.y = f.2 ∧ e.y = g.2 ∧
        e.x.1 = f.1.1 + 1 ∧ e.x.1 = g.1.1) ∨
      (e.y = g.2 ∧ e.y = f.2 ∧
        e.x.1 = g.1.1 + 1 ∧ e.x.1 = f.1.1) := by sorry
