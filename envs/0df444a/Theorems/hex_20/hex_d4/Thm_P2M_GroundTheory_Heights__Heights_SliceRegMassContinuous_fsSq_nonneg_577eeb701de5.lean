-- Prove2me | Theorems.hex_20.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_fsSq_nonneg_577eeb701de5
-- name    : P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_fsSq_nonneg_577eeb701de5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:02.212823+00:00
-- url     : https://prove2.me/theorems/20d4697e-4f79-5350-9e91-b9f0757fb81d
-- title:
--   P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous fs Sq nonneg 577eeb701de5: P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous fs Sq nonneg 577eeb701de5
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous fs Sq nonneg 577eeb701de5 construction uses the P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous fs Sq nonneg 577eeb701de5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegMassContinuous.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegMassContinuous.lean#L27-L28

import Mathlib
import Definitions.hex_e7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassContinuous
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_15.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassContinuous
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceRegMassContinuous
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_fsSq_nonneg_577eeb701de5 (h : HermNorm n) (u x : Fin n → ℂ) : 0 ≤ fsSq h u x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceRegMassContinuous».«fsSq_nonneg» := P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_fsSq_nonneg_577eeb701de5
