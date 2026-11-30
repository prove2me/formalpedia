-- Prove2me | Theorems.hex_17.hex_76.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_ratSheet_of_det_ne_zero_dce3d524ba34
-- name    : P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_ratSheet_of_det_ne_zero_dce3d524ba34
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:15:07.336351+00:00
-- url     : https://prove2.me/theorems/17760c16-4213-5aa0-b35a-3939ddea82f4
-- title:
--   P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null exists rat Sheet of det ne zero dce3d524ba34: P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null exists rat Sheet of det ne zero dc
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null exists rat Sheet of det ne zero dce3d524ba34 construction uses the P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null exists rat Sheet of det ne zero dce3d524ba34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L103-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L103-L154

import Mathlib
import Definitions.hex_70.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSheetNoRatNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_be.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSheetNoRatNull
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
open GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_ratSheet_of_det_ne_zero_dce3d524ba34 {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {p : Fin d → MvPolynomial (Fin n) ℂ} {q : MvPolynomial (Fin n) ℂ} {x : Fin n → ℂ}
    {s : (Fin d → ℂ) → Fin n → ℂ} (hs : IsSheetAt J A x s) (hqx : eval x q ≠ 0)
    (hdet : (ReciprocityTheory.AnForm.A.jacC (fun w => RatChart.ratMap p q (s w)) (A *ᵥ x)).det ≠ 0) :
    ∃ s', RatChart.IsRatSheetAt J p q x s' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartSheetNoRatNull».«exists_ratSheet_of_det_ne_zero» := P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_ratSheet_of_det_ne_zero_dce3d524ba34
