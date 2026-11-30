-- Prove2me | Theorems.hex_44.hex_31.Thm_GroundTheory_Automorphic_Measures_LinearChart_map_mul_right_haar
-- name    : GroundTheory.Automorphic.Measures.LinearChart.map_mul_right_haar
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:59:47.799547+00:00
-- url     : https://prove2.me/theorems/4431a3a0-ef37-4427-a08b-64b261aba67a
-- title:
--   Linear Chart: map mul right haar
-- statement:
--   The Linear Chart construction uses the map mul right haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MeasuresChart.lean#L253-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MeasuresChart.lean#L253-L258

import Mathlib
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_1f.hex_3c.Def_GroundTheory_AutomorphicForms_MeasuresChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Measure Topology Filter Set ValuativeRel
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Measures
open GroundTheory.Automorphic.Measures.LinearChart
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Fintype ι]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] (C : LinearChart F ι G)
variable (μ₀ : Measure (ι → F)) [μ₀.IsAddHaarMeasure]
variable [LocallyCompactSpace G]
variable [T2Space G] [TotallyDisconnectedSpace G]

theorem GroundTheory.Automorphic.Measures.LinearChart.map_mul_right_haar (h : G) :
    map (· * h) (C.haar μ₀) = (C.leftModulus h / C.rightModulus h) • C.haar μ₀ := by sorry
