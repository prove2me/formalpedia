-- Prove2me | Theorems.hex_1d.hex_92.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_rankFourBuildingAdjacencyOne_comm_three
-- name    : QEC.Coding.HighDimensionalExpander.SphericalHecke.rankFourBuildingAdjacencyOne_comm_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T12:36:16.600199+00:00
-- url     : https://prove2.me/theorems/1d92bfeb-d999-4c9c-804b-5e5e0235383c
-- title:
--   Spherical Hecke: rank Four Building Adjacency One comm three
-- statement:
--   The first and third rank-four color adjacency operators commute.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/Spectrum/UniversalBuildingSpectrum.lean#L1102-L1109
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/Spectrum/UniversalBuildingSpectrum.lean#L1102-L1109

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

theorem QEC.Coding.HighDimensionalExpander.SphericalHecke.rankFourBuildingAdjacencyOne_comm_three
    (k : Type u) [Field k] [Finite k] :
    rankFourBuildingAdjacencyOne k ∘L rankFourBuildingAdjacencyThree k =
      rankFourBuildingAdjacencyThree k ∘L rankFourBuildingAdjacencyOne k := by sorry
