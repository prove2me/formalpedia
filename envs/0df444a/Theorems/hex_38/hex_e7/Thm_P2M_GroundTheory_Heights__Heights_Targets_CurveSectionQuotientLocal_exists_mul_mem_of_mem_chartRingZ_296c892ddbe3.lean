-- Prove2me | Theorems.hex_38.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientLocal_exists_mul_mem_of_mem_chartRingZ_296c892ddbe3
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientLocal_exists_mul_mem_of_mem_chartRingZ_296c892ddbe3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:38:14.683592+00:00
-- url     : https://prove2.me/theorems/38e7fc42-dcaa-51fd-90f2-06268318cddc
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Local exists mul mem of mem chart Ring Z 296c892ddbe3: P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Local exist
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Local exists mul mem of mem chart Ring Z 296c892ddbe3 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Local exists mul mem of mem chart Ring Z 296c892ddbe3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotLocal.lean#L34-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotLocal.lean#L34-L58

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientLocal_exists_mul_mem_of_mem_chartRingZ_296c892ddbe3 (m : Ideal (curveRing y)) (hm : m.IsPrime) (c : ∀ k, ι k)
    (h : ∀ p : Σ k, ι k, ∃ a b : curveRing y, b ∉ m ∧ (b : Ω) * (y p / y ⟨p.1, c p.1⟩) = a)
    {z : Ω} (hz : z ∈ chartRingZ y c) :
    ∃ a b : curveRing y, b ∉ m ∧ (b : Ω) * z = a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveSectionQuotientLocal».«exists_mul_mem_of_mem_chartRingZ» := P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientLocal_exists_mul_mem_of_mem_chartRingZ_296c892ddbe3
