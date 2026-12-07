-- Prove2me | solution 2 for BN.continuous_add_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:53:04.504114+00:00
-- url     : https://prove2.me/submissions/17b20143-afc8-482b-b0d1-4b4db57b1983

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
theorem solution :
    Continuous fun p : (V → ℝ) × (V → ℝ) =>
      vecMulVec p.1 p.1 + vecMulVec p.2 p.2 := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
