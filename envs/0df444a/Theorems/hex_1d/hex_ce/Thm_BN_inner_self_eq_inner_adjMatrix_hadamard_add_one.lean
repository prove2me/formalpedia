-- Prove2me | Theorems.hex_1d.hex_ce.Thm_BN_inner_self_eq_inner_adjMatrix_hadamard_add_one
-- name    : BN.inner_self_eq_inner_adjMatrix_hadamard_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:27:07.651124+00:00
-- url     : https://prove2.me/theorems/1dced676-bf41-5281-a706-72283dab786b
-- title:
--   BN: inner self eq inner adj Matrix hadamard add one
-- statement:
--   The BN construction uses the inner self eq inner adj Matrix hadamard add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L519-L523
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L519-L523

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem BN.inner_self_eq_inner_adjMatrix_hadamard_add_one {X : Matrix V V ℝ}
    (hX : ChiVec3Feasible G X) :
    inner X X = inner (G.adjMatrix ℝ) (X ⊙ X) + 1 := by sorry
