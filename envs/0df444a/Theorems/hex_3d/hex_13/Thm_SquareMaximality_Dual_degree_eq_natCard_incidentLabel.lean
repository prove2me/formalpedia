-- Prove2me | Theorems.hex_3d.hex_13.Thm_SquareMaximality_Dual_degree_eq_natCard_incidentLabel
-- name    : SquareMaximality.Dual.degree_eq_natCard_incidentLabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:07.529402+00:00
-- url     : https://prove2.me/theorems/3d13a479-60cc-5483-8a0b-076536b08fa1
-- title:
--   Dual: degree eq nat Card incident Label
-- statement:
--   For a loopless labelled multigraph, the Laplacian degree is the number
--   of incident labels.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L463-L484
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L463-L484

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

theorem SquareMaximality.Dual.degree_eq_natCard_incidentLabel {V E : Type*}
    [Fintype V] [Finite E] (G : LabeledMultigraph V E)
    (hloop : ∀ e, ¬G.IsLoop e) (u : V) :
    G.degree u = Nat.card (IncidentLabel G u) := by sorry
