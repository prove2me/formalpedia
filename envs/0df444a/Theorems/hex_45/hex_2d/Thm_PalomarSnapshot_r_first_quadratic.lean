-- Prove2me | Theorems.hex_45.hex_2d.Thm_PalomarSnapshot_r_first_quadratic
-- name    : PalomarSnapshot.r_first_quadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:44:54.760322+00:00
-- url     : https://prove2.me/theorems/452d45fa-db77-5ef1-86bb-028847b940f1
-- title:
--   Palomar Snapshot: r first quadratic
-- statement:
--   First quadratic transformation (6.9): all t, beta, with positive-real-part unsquared variables.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L171-L175
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L171-L175

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]

theorem PalomarSnapshot.r_first_quadratic (t β x y : ℂ) (hx : 0 < x.re) (hy : 0 < y.re) :
    regR (2 * t) ![β, β] ![x, y] =
      ((2 : ℂ) ^ (1 - 2 * β) * (Real.sqrt Real.pi : ℂ) * (Gamma β)⁻¹) *
        regR t ![β + t, 1 / 2 - t] ![((x + y) / 2) ^ 2, x * y] := by sorry
