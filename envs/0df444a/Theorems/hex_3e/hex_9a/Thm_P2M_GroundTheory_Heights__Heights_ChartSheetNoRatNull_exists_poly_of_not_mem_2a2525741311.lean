-- Prove2me | Theorems.hex_3e.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_poly_of_not_mem_2a2525741311
-- name    : P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_poly_of_not_mem_2a2525741311
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:15:05.718293+00:00
-- url     : https://prove2.me/theorems/3e9a5c4d-938b-5432-9854-b6c5312e4de6
-- title:
--   P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null exists poly of not mem 2a2525741311: P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null exists poly of not mem 2a2525741311
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null exists poly of not mem 2a2525741311 construction uses the P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null exists poly of not mem 2a2525741311 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L27-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L27-L54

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

theorem P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_poly_of_not_mem_2a2525741311 {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {q : MvPolynomial (Fin n) ℂ} (hJ : J.IsPrime) (hA : IsFiniteProjection J A) (hq : q ∉ J) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧ ∀ x ∈ zeroSet J, eval x q = 0 → eval (A *ᵥ x) c = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartSheetNoRatNull».«exists_poly_of_not_mem» := P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_poly_of_not_mem_2a2525741311
