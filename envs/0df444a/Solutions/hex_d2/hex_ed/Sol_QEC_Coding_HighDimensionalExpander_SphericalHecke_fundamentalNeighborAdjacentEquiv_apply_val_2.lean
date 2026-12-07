-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.SphericalHecke.fundamentalNeighborAdjacentEquiv_apply_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:09:59.855312+00:00
-- url     : https://prove2.me/submissions/14955717-626a-4c4a-b3b0-614ba9e64012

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
  rfl
