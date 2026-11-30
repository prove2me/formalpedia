-- Prove2me | solution 1 for BN.continuous_add_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:06:34.467789+00:00
-- url     : https://prove2.me/submissions/53f0e84e-8b23-405d-a8ff-c2acbf0b9a2c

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
import Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add


set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution :
    Continuous fun p : (V → ℝ) × (V → ℝ) =>
      vecMulVec p.1 p.1 + vecMulVec p.2 p.2 :=
  (continuous_id.matrix_vecMulVec continuous_id).comp continuous_fst |>.add <|
    (continuous_id.matrix_vecMulVec continuous_id).comp continuous_snd
end BN
