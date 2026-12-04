-- Prove2me | Theorems.hex_07.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_mem_of_chartMono_mul_10a664f6881e
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_mem_of_chartMono_mul_10a664f6881e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:27:43.386153+00:00
-- url     : https://prove2.me/theorems/0777ce7f-aa69-58a6-a2b6-7418eaf604ed
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart mem of chart Mono mul 10a664f6881e: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart mem of chart Mono mul
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart mem of chart Mono mul 10a664f6881e construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart mem of chart Mono mul 10a664f6881e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L67-L70

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_43.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveVerticalPointChart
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_mem_of_chartMono_mul_10a664f6881e {W : Ideal (MRing ι)} (hWp : W.IsPrime) {c : ∀ k, ι k}
    (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ W) {e : K → ℕ} {f : MRing ι}
    (h : HilbertSamuel.SmallSectionsNonzero.chartMono c e * f ∈ W) : f ∈ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointChart».«mem_of_chartMono_mul» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_mem_of_chartMono_mul_10a664f6881e
