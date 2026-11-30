-- Prove2me | Theorems.hex_24.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_exists_limit_70e448cd799a
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_exists_limit_70e448cd799a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:16:24.006888+00:00
-- url     : https://prove2.me/theorems/24b0c53f-fa30-5373-a7a4-852ad6ea0afc
-- title:
--   P2 M Ground Theory Heights  Heights Targets Res Above Cover exists limit 70e448cd799a: P2 M Ground Theory Heights  Heights Targets Res Above Cover exists limit 70e448cd799a
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Res Above Cover exists limit 70e448cd799a construction uses the P2 M Ground Theory Heights  Heights Targets Res Above Cover exists limit 70e448cd799a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L96-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L96-L114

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

theorem P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_exists_limit_70e448cd799a {P J : Ideal (MRing ι)} {e : ℕ} (R : AnLogRes P J e) {α : Type*}
    {l : Filter α} [l.NeBot] {v : α → (Σ k, ι k) → ℂ} {v₀ : (Σ k, ι k) → ℂ}
    (hv : Tendsto v l (𝓝 v₀)) (hv₀ : ∀ k, ∃ i, v₀ ⟨k, i⟩ ≠ 0)
    (hex : ∀ᶠ a in l, ∃ x, SameOrbit (v a) (R.lift x x)) :
    ∃ (F : Ultrafilter α) (x : α → R.X) (x₀ : R.X), (F : Filter α) ≤ l ∧
      Tendsto x F (𝓝 x₀) ∧ SameOrbit v₀ (R.lift x₀ x₀) ∧
      ∀ᶠ a in (F : Filter α), x a ∈ R.U x₀ ∧ SameOrbit (v a) (R.lift x₀ (x a)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ResAboveCover».«exists_limit» := P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_exists_limit_70e448cd799a
