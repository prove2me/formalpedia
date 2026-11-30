-- Prove2me | solution 1 for BN.continuous_inner_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:07:18.371155+00:00
-- url     : https://prove2.me/submissions/9079dcce-e89f-4dd5-8a27-6b6fc3d7f661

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
import Theorems.hex_dd.hex_af.Thm_BN_inner_self


set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution : Continuous fun X : Matrix V V ℝ => inner X X := by
  simp_rw [inner_self]
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_apply_apply i j).pow 2
end BN
