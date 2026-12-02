-- Prove2me | Theorems.hex_42.hex_fa.Thm_SquareMaximality_Dual_simpleEdgeLabeledGraph_reducedLaplacian
-- name    : SquareMaximality.Dual.simpleEdgeLabeledGraph_reducedLaplacian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:22:48.39416+00:00
-- url     : https://prove2.me/theorems/42fa4f9d-f964-5377-a185-60aa337ef480
-- title:
--   Dual: simple Edge Labeled Graph reduced Laplacian
-- statement:
--   The Dual construction uses the simple Edge Labeled Graph reduced Laplacian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L128-L134
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L128-L134

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u

theorem SquareMaximality.Dual.simpleEdgeLabeledGraph_reducedLaplacian
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) :
    (simpleEdgeLabeledGraph G).reducedLaplacian ℤ root =
      reducedLapMatrix G root := by sorry
