-- Prove2me | Theorems.hex_3b.hex_28.Thm_P2M_GroundTheory_Heights__Heights_SliceBranchInt_hypIncl_tail_599f968dbc3c
-- name    : P2M_GroundTheory_Heights__Heights_SliceBranchInt_hypIncl_tail_599f968dbc3c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:12:55.012618+00:00
-- url     : https://prove2.me/theorems/3b28cb1c-0c6f-5b95-9273-8d2991e45a47
-- title:
--   P2 M Ground Theory Heights  Heights Slice Branch Int hyp Incl tail 599f968dbc3c: P2 M Ground Theory Heights  Heights Slice Branch Int hyp Incl tail 599f968dbc3c
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Branch Int hyp Incl tail 599f968dbc3c construction uses the P2 M Ground Theory Heights  Heights Slice Branch Int hyp Incl tail 599f968dbc3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBranchInt.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBranchInt.lean#L36-L40

import Mathlib
import Definitions.hex_be.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBranchInt
import Definitions.hex_01.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StParamChartInt
import Definitions.hex_f9.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchProperAtPoint
import Definitions.hex_30.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceImmersiveGeneral
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_9a.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBranchInt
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
open GroundTheory.Heights₂.Heights.SliceBranchInt
open ReciprocityTheory.AnForm.A (hypIncl)

theorem P2M_GroundTheory_Heights__Heights_SliceBranchInt_hypIncl_tail_599f968dbc3c {d : ℕ} (t : Fin (d + 1) → ℂ) (ht : t 0 = 0) :
    hypIncl (Fin.tail t) = t ∧ ‖Fin.tail t‖ ≤ ‖t‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBranchInt».«hypIncl_tail» := P2M_GroundTheory_Heights__Heights_SliceBranchInt_hypIncl_tail_599f968dbc3c
