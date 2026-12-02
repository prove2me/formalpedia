-- Prove2me | Theorems.hex_02.hex_fb.Thm_SquareMaximality_Dual_dirichletObjective_effectivePotential
-- name    : SquareMaximality.Dual.dirichletObjective_effectivePotential
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:23:30.430531+00:00
-- url     : https://prove2.me/theorems/02fb92a0-b0f2-5d3a-a797-d881484d2dcd
-- title:
--   Dual: dirichlet Objective effective Potential
-- statement:
--   The canonical voltage attains the Dirichlet maximum.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L949-L981
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L949-L981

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

theorem SquareMaximality.Dual.dirichletObjective_effectivePotential
    (hCofactor : TwoForestCofactorInput)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (a b : V) (hab : a ≠ b)
    (hnotadj : ¬G.Adj a b) :
    dirichletObjective G a b (effectivePotential G a b hab) =
      twoForestResistance G a b := by sorry
