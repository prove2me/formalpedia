-- Prove2me | Theorems.hex_02.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_mem_formIdeal_6a8dbf5aa821
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_mem_formIdeal_6a8dbf5aa821
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:36:16.873669+00:00
-- url     : https://prove2.me/theorems/0207ab8e-97cd-5c31-a261-bc7cd5c1cf9f
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective mem form Ideal 6a8dbf5aa821: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective mem form Ideal 6a8d
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective mem form Ideal 6a8dbf5aa821 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective mem form Ideal 6a8dbf5aa821 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L87-L91

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_30.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MemMCoordIdealIff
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo HilbertSamuel.SectionBounded
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointSurjective
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_mem_formIdeal_6a8dbf5aa821 {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} {hc : ∀ k, y ⟨k, c k⟩ ≠ 0}
    {Q : Ideal (MRing ι)} {b : curveRing y} :
    b ∈ formIdeal y c hc Q ↔ ∃ (e : K → ℕ) (g : MRing ι), IsMultiHomog g e ∧
      aeval y g = (b : Ω) * ∏ k, y ⟨k, c k⟩ ^ e k ∧ g ∈ Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointSurjective».«mem_formIdeal» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_mem_formIdeal_6a8dbf5aa821
