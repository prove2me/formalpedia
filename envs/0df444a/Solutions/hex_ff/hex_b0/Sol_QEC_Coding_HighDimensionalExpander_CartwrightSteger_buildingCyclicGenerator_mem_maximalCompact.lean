-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.buildingCyclicGenerator_mem_maximalCompact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T12:51:47.376693+00:00
-- url     : https://prove2.me/submissions/09dc4e67-56a0-4b75-b63e-f6ade4c9148a

import Definitions.hex_0e.hex_1d.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Order_Reduction
import Definitions.hex_16.hex_33.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_FrobeniusCharpoly
import Definitions.hex_5b.hex_9f.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_BuildingAdjacency
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
import Definitions.hex_e0.hex_a3.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_BuildingAction
import Theorems.hex_37.hex_06.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_mk_powerSeriesGeneralLinearToLocal_mem_maximalCompact


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped MatrixGroups
namespace QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem _root_.solution
    (P : BasePrime) (r : Rank) :
    Matrix.ProjGenLinGroup.mk (buildingCyclicGeneratorGL P r) ∈
      SphericalHecke.maximalCompact (BaseField P) r.matrixRank := by
  rw [← buildingCyclicGeneratorIntegralGL_toLocal P r]
  exact SphericalHecke.mk_powerSeriesGeneralLinearToLocal_mem_maximalCompact _
end QEC.Coding.HighDimensionalExpander.CartwrightSteger
