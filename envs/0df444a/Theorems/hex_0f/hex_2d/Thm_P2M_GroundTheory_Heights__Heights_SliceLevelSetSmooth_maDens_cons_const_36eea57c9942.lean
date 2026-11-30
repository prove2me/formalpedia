-- Prove2me | Theorems.hex_0f.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_maDens_cons_const_36eea57c9942
-- name    : P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_maDens_cons_const_36eea57c9942
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:48.558619+00:00
-- url     : https://prove2.me/theorems/0f2dd9dd-e025-57b3-ab42-2c3c86b975fd
-- title:
--   P2 M Ground Theory Heights  Heights Slice Level Set Smooth ma Dens cons const 36eea57c9942: P2 M Ground Theory Heights  Heights Slice Level Set Smooth ma Dens cons const 36eea57c9942
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Level Set Smooth ma Dens cons const 36eea57c9942 construction uses the P2 M Ground Theory Heights  Heights Slice Level Set Smooth ma Dens cons const 36eea57c9942 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSetSmooth.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSetSmooth.lean#L81-L88

import Mathlib
import Definitions.hex_f6.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSetSmooth
import Definitions.hex_47.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOnChart
import Definitions.hex_a3.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogNormGradDensNonneg
import Definitions.hex_04.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StMaDensChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_1b.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_b5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StokesOffDiscriminantWindow
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_c5.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_SliceCut
import Definitions.hex_d0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSetSmooth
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
open GroundTheory.Heights₂.Heights.SliceLevelSetSmooth
variable {ψ : ℝ → ℝ}

theorem P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_maDens_cons_const_36eea57c9942 {D : ℕ} (a : ℝ) (φ : Fin D → (Fin (D + 1) → ℂ) → ℝ) (y : Fin (D + 1) → ℂ) :
    maDens (Fin.cons (fun _ => a) φ) y = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceLevelSetSmooth».«maDens_cons_const» := P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_maDens_cons_const_36eea57c9942
