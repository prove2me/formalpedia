-- Prove2me | Theorems.hex_0e.hex_9c.Thm_BN_cliqueNum_le_chiVec3
-- name    : BN.cliqueNum_le_chiVec3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:25:01.931564+00:00
-- url     : https://prove2.me/theorems/0e9c3cf1-d677-58c2-97be-0f8959574f0a
-- title:
--   BN: clique Num le chi Vec3
-- statement:
--   A maximum clique witnesses `ω(G) ≤ χ''_{vec,3}(G)`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L472-L485
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L472-L485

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

theorem BN.cliqueNum_le_chiVec3 [Nonempty V] :
    (G.cliqueNum : ℝ) ≤ chiVec3 G := by sorry
