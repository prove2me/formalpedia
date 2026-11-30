-- Prove2me | Theorems.hex_28.hex_3b.Thm_BN_chiVec3_eq_cliqueNum
-- name    : BN.chiVec3_eq_cliqueNum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:33:27.935245+00:00
-- url     : https://prove2.me/theorems/283b2c8b-5568-47a4-8ec8-a9a59f648133
-- title:
--   BN: chi Vec3 eq clique Num
-- statement:
--   **CG10.** Corollary `cor:parameter`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L564-L566
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L564-L566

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

theorem BN.chiVec3_eq_cliqueNum [Nonempty V] :
    chiVec3 G = G.cliqueNum := by sorry
