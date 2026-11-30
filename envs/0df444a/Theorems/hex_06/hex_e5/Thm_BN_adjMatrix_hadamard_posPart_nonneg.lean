-- Prove2me | Theorems.hex_06.hex_e5.Thm_BN_adjMatrix_hadamard_posPart_nonneg
-- name    : BN.adjMatrix_hadamard_posPart_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:02:13.389712+00:00
-- url     : https://prove2.me/theorems/06e579f2-3e04-54c7-ad68-f8f799d6e884
-- title:
--   BN: adj Matrix hadamard pos Part nonneg
-- statement:
--   **CG04.** `A_G ⊙ X₊` is entrywise nonnegative.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L513-L516
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L513-L516

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem BN.adjMatrix_hadamard_posPart_nonneg (X : Matrix V V ℝ) (i j : V) :
    0 ≤ (G.adjMatrix ℝ ⊙ posPart X) i j := by sorry
