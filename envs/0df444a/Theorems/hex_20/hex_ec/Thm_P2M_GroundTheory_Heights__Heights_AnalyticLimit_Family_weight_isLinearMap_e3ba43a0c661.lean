-- Prove2me | Theorems.hex_20.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_weight_isLinearMap_e3ba43a0c661
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_weight_isLinearMap_e3ba43a0c661
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:41:30.615653+00:00
-- url     : https://prove2.me/theorems/20ec4e74-eaba-468d-a5fa-9d3aeb0f7f73
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Family weight is Linear Map e3ba43a0c661: P2 M Ground Theory Heights  Heights Analytic Limit Family weight is Linear Map e3ba43a0c661
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Family weight is Linear Map e3ba43a0c661 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Family weight is Linear Map e3ba43a0c661 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/LinearWeights.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/LinearWeights.lean#L23-L33

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_86.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_KaehlerBound
import Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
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
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_weight_isLinearMap_e3ba43a0c661 (F : Family A) {Λ : Type*} [AddCommGroup Λ] [Module ℝ Λ]
    (φ₀ φc : Λ →ₗ[ℝ] (X → ℝ)) (c : Λ →ₗ[ℝ] (Fin F.m → ℝ)) (t : ℝ) :
    IsLinearMap ℝ (F.weight φ₀ φc c t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«Family».«weight_isLinearMap» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_weight_isLinearMap_e3ba43a0c661
