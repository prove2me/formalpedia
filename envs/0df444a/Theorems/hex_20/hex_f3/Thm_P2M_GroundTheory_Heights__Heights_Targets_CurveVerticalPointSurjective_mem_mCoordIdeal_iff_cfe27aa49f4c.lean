-- Prove2me | Theorems.hex_20.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_mem_mCoordIdeal_iff_cfe27aa49f4c
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_mem_mCoordIdeal_iff_cfe27aa49f4c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:10:28.993864+00:00
-- url     : https://prove2.me/theorems/20f30d1a-d7c0-5937-9509-64440659bb87
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective mem m Coord Ideal iff cfe27aa49f4c: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective mem m Coord
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective mem m Coord Ideal iff cfe27aa49f4c construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective mem m Coord Ideal iff cfe27aa49f4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L25-L28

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_mem_mCoordIdeal_iff_cfe27aa49f4c {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) {g : MRing ι} {d : K → ℕ}
    (hg : IsMultiHomog g d) : g ∈ mCoordIdeal y ↔ aeval y g = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointSurjective».«mem_mCoordIdeal_iff» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_mem_mCoordIdeal_iff_cfe27aa49f4c
