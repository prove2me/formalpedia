-- Prove2me | solution 3 for QEC.Coding.HighDimensionalExpander.SphericalHecke.fundamentalNeighborAdjacentEquiv_apply_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:50:14.533967+00:00
-- url     : https://prove2.me/submissions/e72e8bf1-2822-42b7-b073-c5af70dd46b3

import Definitions.hex_5b.hex_9f.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_BuildingAdjacency
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_50.hex_bf.Def_QEC_Coding_HighDimensionalExpander_Spectrum_UniversalBuildingSpectrum
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open scoped MatrixGroups LocalTopology Pointwise lp ENNReal InnerProduct
open HeckeFunction MeasureTheory
universe u v
theorem solution
    (k : Type u) [Field k] [Finite k] (d r : ℕ)
    (x : BuildingVertex k d)
    (q : {q // q ∈ fundamentalNeighborCosets k d r}) :
    (fundamentalNeighborAdjacentEquiv k d r x q).1 = x.out • q.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold fundamentalNeighborAdjacentEquiv; try unfold x.out; first | rfl | simp_all | ring | omega | grind | aesop)
