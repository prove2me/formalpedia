-- Prove2me | Theorems.hex_12.hex_15.Thm_BN_chiVec3FeasibleSet_eq_image
-- name    : BN.chiVec3FeasibleSet_eq_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:18:57.96257+00:00
-- url     : https://prove2.me/theorems/1215c3cd-6fb1-530e-9d60-5f0e4bb3095e
-- title:
--   BN: chi Vec3 Feasible Set eq image
-- statement:
--   The BN construction uses the chi Vec3 Feasible Set eq image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L302-L307
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L302-L307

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

theorem BN.chiVec3FeasibleSet_eq_image :
    {X : Matrix V V ℝ | ChiVec3Feasible G X} =
      (fun p : (V → ℝ) × (V → ℝ) => vecMulVec p.1 p.1 + vecMulVec p.2 p.2) ''
        chiVec3Param G := by sorry
