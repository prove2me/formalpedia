-- Prove2me | Theorems.hex_35.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chartPrimeB_isPrime_6d1dbc3b85c8
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chartPrimeB_isPrime_6d1dbc3b85c8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:23.318965+00:00
-- url     : https://prove2.me/theorems/358a0ef1-f781-5f50-9cc2-e8952c8143ef
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart chart Prime B is Prime 6d1dbc3b85c8: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart chart Prime B is Prim
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart chart Prime B is Prime 6d1dbc3b85c8 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart chart Prime B is Prime 6d1dbc3b85c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L138-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L138-L157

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chartPrimeB_isPrime_6d1dbc3b85c8 (y : (Σ k, ι k) → Ω) {c : ∀ k, ι k} {W : Ideal (MRing ι)}
    (hPW : mCoordIdeal y ≤ W) (hWp : W.IsPrime) (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ W)
    (hyc : ∀ k, y ⟨k, c k⟩ ≠ 0) : (chartPrimeB y c W hyc).IsPrime := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointChart».«chartPrimeB_isPrime» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chartPrimeB_isPrime_6d1dbc3b85c8
