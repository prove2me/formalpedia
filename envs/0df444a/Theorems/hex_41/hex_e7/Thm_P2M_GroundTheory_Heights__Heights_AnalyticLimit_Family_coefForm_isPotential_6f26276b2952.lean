-- Prove2me | Theorems.hex_41.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefForm_isPotential_6f26276b2952
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefForm_isPotential_6f26276b2952
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:01:59.922602+00:00
-- url     : https://prove2.me/theorems/41e7f717-cb3e-5311-8be1-e3fa9d9ea697
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Family coef Form is Potential 6f26276b2952: P2 M Ground Theory Heights  Heights Analytic Limit Family coef Form is Potential 6f26276b2952
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Family coef Form is Potential 6f26276b2952 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Family coef Form is Potential 6f26276b2952 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceStatements.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceStatements.lean#L58-L63

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_46.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergySum
import Definitions.hex_ea.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Telescoping
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens chartPartMeasure
  existsPartition)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefForm_isPotential_6f26276b2952 (F : Family A) {a : LocPot X} (ha : IsPotential A a)
    (x : Option (Fin F.m) → ℝ) {t : ℝ} (ht : F.Admissible t) : IsPotential A (F.coefForm a x t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«Family».«coefForm_isPotential» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefForm_isPotential_6f26276b2952
