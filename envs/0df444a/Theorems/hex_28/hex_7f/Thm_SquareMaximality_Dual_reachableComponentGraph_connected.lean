-- Prove2me | Theorems.hex_28.hex_7f.Thm_SquareMaximality_Dual_reachableComponentGraph_connected
-- name    : SquareMaximality.Dual.reachableComponentGraph_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:22:48.122318+00:00
-- url     : https://prove2.me/theorems/287f23b2-30b5-552c-ab9f-4f8d16943e93
-- title:
--   Dual: reachable Component Graph connected
-- statement:
--   The induced graph on a reachable component is connected.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1459-L1467
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1459-L1467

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

theorem SquareMaximality.Dual.reachableComponentGraph_connected
    {V : Type*} (G : SimpleGraph V) (a : V) :
    (reachableComponentGraph G a).Connected := by sorry
