-- Prove2me | Theorems.hex_20.hex_37.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_limit_4c2066d515e4
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_limit_4c2066d515e4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:16:36.097331+00:00
-- url     : https://prove2.me/theorems/2037be1f-7306-5203-910b-2c276c42f744
-- title:
--   P2 M Ground Theory Heights  Heights Targets Res Above Cover limit 4c2066d515e4: P2 M Ground Theory Heights  Heights Targets Res Above Cover limit 4c2066d515e4
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Res Above Cover limit 4c2066d515e4 construction uses the P2 M Ground Theory Heights  Heights Targets Res Above Cover limit 4c2066d515e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L80-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L80-L92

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
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_limit_4c2066d515e4 {P J : Ideal (MRing ι)} {e : ℕ} (R : AnLogRes P J e) {α : Type*}
    {l : Filter α} [l.NeBot] {v : α → (Σ k, ι k) → ℂ} {x : α → R.X} {v₀ : (Σ k, ι k) → ℂ}
    {x₀ : R.X} (hv : Tendsto v l (𝓝 v₀)) (hx : Tendsto x l (𝓝 x₀))
    (hvx : ∀ᶠ a in l, SameOrbit (v a) (R.lift (x a) (x a))) (hv₀ : ∀ k, ∃ i, v₀ ⟨k, i⟩ ≠ 0) :
    SameOrbit v₀ (R.lift x₀ x₀) ∧
      ∀ᶠ a in l, x a ∈ R.U x₀ ∧ SameOrbit (v a) (R.lift x₀ (x a)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ResAboveCover».«limit» := P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_limit_4c2066d515e4
