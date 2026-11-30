-- Prove2me | Theorems.hex_17.hex_63.Thm_BN_inner_adjMatrix_hadamard_self_eq_sum_posPart_sq
-- name    : BN.inner_adjMatrix_hadamard_self_eq_sum_posPart_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:25:27.938635+00:00
-- url     : https://prove2.me/theorems/1763c5fd-2438-5ef4-8eca-51e937babf3f
-- title:
--   BN: inner adj Matrix hadamard self eq sum pos Part sq
-- statement:
--   The BN construction uses the inner adj Matrix hadamard self eq sum pos Part sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L495-L504
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L495-L504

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

theorem BN.inner_adjMatrix_hadamard_self_eq_sum_posPart_sq {X : Matrix V V ℝ}
    (hnn : ∀ i j, G.Adj i j → 0 ≤ X i j) :
    inner (G.adjMatrix ℝ) (X ⊙ X) =
      ∑ i, ∑ j, G.adjMatrix ℝ i j * (posPart X i j) ^ 2 := by sorry
