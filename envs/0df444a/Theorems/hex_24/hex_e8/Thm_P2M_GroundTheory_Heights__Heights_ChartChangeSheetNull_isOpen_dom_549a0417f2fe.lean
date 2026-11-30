-- Prove2me | Theorems.hex_24.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_isOpen_dom_549a0417f2fe
-- name    : P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_isOpen_dom_549a0417f2fe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:20:02.30543+00:00
-- url     : https://prove2.me/theorems/24e8be55-c874-503a-877f-0ef40835bf9f
-- title:
--   P2 M Ground Theory Heights  Heights Chart Change Sheet Null is Open dom 549a0417f2fe: P2 M Ground Theory Heights  Heights Chart Change Sheet Null is Open dom 549a0417f2fe
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Change Sheet Null is Open dom 549a0417f2fe construction uses the P2 M Ground Theory Heights  Heights Chart Change Sheet Null is Open dom 549a0417f2fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L63-L67

import Mathlib
import Definitions.hex_4d.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeSheetNull
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_dc.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeSheetNull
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
noncomputable section
open GroundTheory.Heights₂.Heights.ChartChangeSheetNull
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_isOpen_dom_549a0417f2fe {Us : Set (Fin d → ℂ)} {s : (Fin d → ℂ) → Fin n → ℂ} {U : Set (Fin n → ℂ)}
    (u : Fin n → ℂ) (hUs : IsOpen Us) (hsd : DifferentiableOn ℂ s Us) (hU : IsOpen U) :
    IsOpen (Us ∩ s ⁻¹' (U ∩ {x | linEval u x ≠ 0})) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartChangeSheetNull».«isOpen_dom» := P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_isOpen_dom_549a0417f2fe
