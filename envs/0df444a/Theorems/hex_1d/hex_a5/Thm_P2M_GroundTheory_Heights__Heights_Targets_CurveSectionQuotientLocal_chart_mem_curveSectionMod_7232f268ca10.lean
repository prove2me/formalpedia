-- Prove2me | Theorems.hex_1d.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientLocal_chart_mem_curveSectionMod_7232f268ca10
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientLocal_chart_mem_curveSectionMod_7232f268ca10
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:38:12.732242+00:00
-- url     : https://prove2.me/theorems/1da5d914-6a7e-5e9b-a3a9-3da9b38e744b
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Local chart mem curve Section Mod 7232f268ca10: P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Local chart mem cu
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Local chart mem curve Section Mod 7232f268ca10 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Local chart mem curve Section Mod 7232f268ca10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotLocal.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotLocal.lean#L17-L30

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_7f.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveSectionQuotLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalAmple
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveSectionQuotientLocal
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientLocal_chart_mem_curveSectionMod_7232f268ca10 (c : ∀ k, ι k) (d : K → ℕ) :
    ∏ k, y ⟨k, c k⟩ ^ d k ∈ curveSectionMod y (fun k => (d k : ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveSectionQuotientLocal».«chart_mem_curveSectionMod» := P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientLocal_chart_mem_curveSectionMod_7232f268ca10
