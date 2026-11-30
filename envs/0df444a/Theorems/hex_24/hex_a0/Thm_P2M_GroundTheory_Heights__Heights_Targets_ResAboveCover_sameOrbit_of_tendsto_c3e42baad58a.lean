-- Prove2me | Theorems.hex_24.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_of_tendsto_c3e42baad58a
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_of_tendsto_c3e42baad58a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:16:37.866242+00:00
-- url     : https://prove2.me/theorems/24a04d6c-5772-5ada-944b-c06740e5d752
-- title:
--   P2 M Ground Theory Heights  Heights Targets Res Above Cover same Orbit of tendsto c3e42baad58a: P2 M Ground Theory Heights  Heights Targets Res Above Cover same Orbit of tendsto c3e42baad58a
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Res Above Cover same Orbit of tendsto c3e42baad58a construction uses the P2 M Ground Theory Heights  Heights Targets Res Above Cover same Orbit of tendsto c3e42baad58a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L31-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L31-L61

import Mathlib
import Definitions.hex_54.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsResAboveCover
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Topology Filter ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_of_tendsto_c3e42baad58a {α : Type*} {l : Filter α} [l.NeBot]
    {v u : α → (Σ k, ι k) → ℂ} {v₀ u₀ : (Σ k, ι k) → ℂ}
    (hv : Tendsto v l (𝓝 v₀)) (hu : Tendsto u l (𝓝 u₀))
    (hvu : ∀ᶠ a in l, SameOrbit (v a) (u a))
    (hv₀ : ∀ k, ∃ i, v₀ ⟨k, i⟩ ≠ 0) (hu₀ : ∀ k, ∃ i, u₀ ⟨k, i⟩ ≠ 0) :
    SameOrbit v₀ u₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ResAboveCover».«sameOrbit_of_tendsto» := P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_of_tendsto_c3e42baad58a
