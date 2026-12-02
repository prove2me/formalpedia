-- Prove2me | Theorems.hex_0a.hex_3e.Thm_SquareMaximality_Dual_twoForestResistance_antitone
-- name    : SquareMaximality.Dual.twoForestResistance_antitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:25:23.426153+00:00
-- url     : https://prove2.me/theorems/0a3ecb89-b44d-543e-8307-f5c1cf427536
-- title:
--   Dual: two Forest Resistance antitone
-- statement:
--   Adding edges to a connected finite graph cannot increase the
--   two-forest effective resistance.  The only external graph theorem used is
--   the explicit cofactor input above.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1072-L1089
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1072-L1089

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

theorem SquareMaximality.Dual.twoForestResistance_antitone
    (hCofactor : TwoForestCofactorInput)
    {V : Type} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (hGH : G ≤ H) (a b : V) (hab : a ≠ b)
    (hHnotadj : ¬H.Adj a b) :
    twoForestResistance H a b ≤ twoForestResistance G a b := by sorry
