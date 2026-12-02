-- Prove2me | solution 1 for SquareMaximality.Dual.simpleEdgeLabeledGraph_ends_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:24:11.847273+00:00
-- url     : https://prove2.me/submissions/6446e5f8-9bab-40ce-b01e-353663a165d4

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
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} (G : SimpleGraph V) :
    Function.Injective (simpleEdgeLabeledGraph G).ends := by
  intro e f hef
  exact Subtype.ext hef
end SquareMaximality.Dual
