-- Prove2me | Theorems.hex_18.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_vecCons_log_eq_341d46e439f3
-- name    : P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_vecCons_log_eq_341d46e439f3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:36:54.997773+00:00
-- url     : https://prove2.me/theorems/18e29a59-2c66-530f-8362-23e5ff534177
-- title:
--   P2 M Ground Theory Heights  Heights Slice Boundary Bound vec Cons log eq 341d46e439f3: P2 M Ground Theory Heights  Heights Slice Boundary Bound vec Cons log eq 341d46e439f3
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Boundary Bound vec Cons log eq 341d46e439f3 construction uses the P2 M Ground Theory Heights  Heights Slice Boundary Bound vec Cons log eq 341d46e439f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBoundaryBound.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBoundaryBound.lean#L61-L66

import Mathlib
import Definitions.hex_f6.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBoundaryBound
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_d8.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSymm
import Definitions.hex_9d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeChartGram
import Definitions.hex_24.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetLogNormDens
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_06.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBoundaryBound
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi CutOffBoundaryBound
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBoundaryBound

theorem P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_vecCons_log_eq_341d46e439f3 {n e : ℕ} (h : HermNorm n) (f : (Fin n → ℂ) → ℝ) :
    (vecCons f fun _ x => Real.log (h.dualNorm x) : Fin (e + 1) → (Fin n → ℂ) → ℝ) =
      fun k x => (vecCons 0 fun _ => 1 : Fin (e + 1) → ℝ) k * Real.log (h.dualNorm x) +
        (vecCons f fun _ _ => 0 : Fin (e + 1) → (Fin n → ℂ) → ℝ) k x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBoundaryBound».«vecCons_log_eq» := P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_vecCons_log_eq_341d46e439f3
