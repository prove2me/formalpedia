-- Prove2me | Theorems.hex_46.hex_9c.Thm_BN_bddAbove_image_inner_chiVec3
-- name    : BN.bddAbove_image_inner_chiVec3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:20:21.493131+00:00
-- url     : https://prove2.me/theorems/469cbe2e-900d-510a-ac39-96b0f55b387e
-- title:
--   BN: bdd Above image inner chi Vec3
-- statement:
--   The BN construction uses the bdd Above image inner chi Vec3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L355-L357
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L355-L357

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

theorem BN.bddAbove_image_inner_chiVec3 :
    BddAbove ((fun X : Matrix V V ℝ => inner X X) '' {X | ChiVec3Feasible G X}) := by sorry
