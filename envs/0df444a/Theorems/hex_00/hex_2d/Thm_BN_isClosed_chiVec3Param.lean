-- Prove2me | Theorems.hex_00.hex_2d.Thm_BN_isClosed_chiVec3Param
-- name    : BN.isClosed_chiVec3Param
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:13:50.752129+00:00
-- url     : https://prove2.me/theorems/002d8f3f-9827-51c4-81c4-ee638031bc1c
-- title:
--   BN: is Closed chi Vec3 Param
-- statement:
--   The BN construction uses the is Closed chi Vec3 Param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L198-L241
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L198-L241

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

theorem BN.isClosed_chiVec3Param : IsClosed (chiVec3Param G) := by sorry
