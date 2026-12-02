-- Prove2me | Theorems.hex_22.hex_c1.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mapVertices_ends
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.mapVertices_ends
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:26.509861+00:00
-- url     : https://prove2.me/theorems/22c1b9de-8c51-5e2d-99d6-fc7d7cf4eefe
-- title:
--   Labeled Multigraph: map Vertices ends
-- statement:
--   The Labeled Multigraph construction uses the map Vertices ends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Contraction.lean#L25-L27
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Contraction.lean#L25-L27

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E Q : Type*} (G : LabeledMultigraph V E)

theorem SquareMaximality.Multigraph.LabeledMultigraph.mapVertices_ends (q : V → Q) (e : E) :
    (G.mapVertices q).ends e = Sym2.map q (G.ends e) := by sorry

attribute [defeq] SquareMaximality.Multigraph.LabeledMultigraph.mapVertices_ends
