-- Prove2me | Theorems.hex_0c.hex_99.Thm_SquareMaximality_Multigraph_LabeledMultigraph_maximalMinor_kirchhoffReducedIncidence_sq
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.maximalMinor_kirchhoffReducedIncidence_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:15:24.205274+00:00
-- url     : https://prove2.me/theorems/0c99da9d-f118-5f09-a75f-1b3309ea97c9
-- title:
--   Labeled Multigraph: maximal Minor kirchhoff Reduced Incidence sq
-- statement:
--   The canonical maximal minor used by Gram Cauchy--Binet has the same
--   determinant square as the selected incidence minor used in the combinatorial
--   classification.  The two constructions differ only in their row and column
--   orderings.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeTheorem.lean#L40-L84
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeTheorem.lean#L40-L84

import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open scoped BigOperators Matrix
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
noncomputable section
universe uV uE
variable {V : Type uV} {E : Type uE} [DecidableEq V]
    (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeTheoremDecidableEqE
attribute [local instance 100] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeTheoremDecidable

theorem SquareMaximality.Multigraph.LabeledMultigraph.maximalMinor_kirchhoffReducedIncidence_sq
    [Fintype V] [Fintype E] (root : V) (F : Finset E)
    (hcard : F.card = Fintype.card (AwayFrom root)) :
    GramCauchyBinet.maximalMinor (G.kirchhoffReducedIncidence root) F ^ 2 =
      if G.IsSpanningTree F then 1 else 0 := by sorry
