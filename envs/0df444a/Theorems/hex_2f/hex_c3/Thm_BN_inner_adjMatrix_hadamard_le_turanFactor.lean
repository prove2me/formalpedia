-- Prove2me | Theorems.hex_2f.hex_c3.Thm_BN_inner_adjMatrix_hadamard_le_turanFactor
-- name    : BN.inner_adjMatrix_hadamard_le_turanFactor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:26:52.152617+00:00
-- url     : https://prove2.me/theorems/2fc39dc0-80a7-5e39-ad98-9e477e69a046
-- title:
--   BN: inner adj Matrix hadamard le turan Factor
-- statement:
--   The BN construction uses the inner adj Matrix hadamard le turan Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L513-L517
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L513-L517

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

theorem BN.inner_adjMatrix_hadamard_le_turanFactor {X : Matrix V V ℝ}
    (hX : ChiVec3Feasible G X) :
    inner (G.adjMatrix ℝ) (X ⊙ X) ≤ turanFactor G * inner X X := by sorry
