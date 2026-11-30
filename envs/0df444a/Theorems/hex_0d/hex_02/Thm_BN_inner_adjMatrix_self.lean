-- Prove2me | Theorems.hex_0d.hex_02.Thm_BN_inner_adjMatrix_self
-- name    : BN.inner_adjMatrix_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:00.94635+00:00
-- url     : https://prove2.me/theorems/0d02de87-2c97-57a0-8328-c3f5b099c206
-- title:
--   BN: inner adj Matrix self
-- statement:
--   The Frobenius mass of the adjacency matrix is twice the number of edges.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L96-L100
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L96-L100

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
set_option autoImplicit true
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem BN.inner_adjMatrix_self :
    inner (G.adjMatrix ℝ) (G.adjMatrix ℝ) = 2 * (G.edgeFinset.card : ℝ) := by sorry
