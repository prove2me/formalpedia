-- Prove2me | Theorems.hex_0d.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_proof_36490bd2ce50
-- name    : P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_proof_36490bd2ce50
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T08:58:53.254007+00:00
-- url     : https://prove2.me/theorems/0d1a8eb2-f508-5860-b0d4-248d3374b2d9
-- title:
--   P2 M Ground Theory Heights  Heights Cut Off Boundary Bound proof 36490bd2ce50: P2 M Ground Theory Heights  Heights Cut Off Boundary Bound proof 36490bd2ce50
-- statement:
--   The P2 M Ground Theory Heights  Heights Cut Off Boundary Bound proof 36490bd2ce50 construction uses the P2 M Ground Theory Heights  Heights Cut Off Boundary Bound proof 36490bd2ce50 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PCutOffBoundaryBound.lean#L199-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PCutOffBoundaryBound.lean#L199-L363

import Mathlib
import Definitions.hex_3d.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCutOffBoundaryBound
import Definitions.hex_04.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCutOffBoundaryParts
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_a6.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOff
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_5a.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_OsgoodSeparate
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_64.hex_64.Thm_P2M_GroundTheory_Heights__Heights_CutOffGradient_proof_81aaa98bdfc1
import Theorems.hex_56.hex_df.Thm_P2M_GroundTheory_Heights__Heights_CutOff_proof_fa25535eea0a
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open CutOffBoundaryBound

theorem P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_proof_36490bd2ce50 (hM : ChartMassCompact.Statement) (hL : MaDensLeibniz.Statement)
    (hN : EnergyDensNonneg.Statement) (hS : GradDensSheetBound.Statement) :
    CutOffBoundaryBound.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CutOffBoundaryBound».«proof» := P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_proof_36490bd2ce50
