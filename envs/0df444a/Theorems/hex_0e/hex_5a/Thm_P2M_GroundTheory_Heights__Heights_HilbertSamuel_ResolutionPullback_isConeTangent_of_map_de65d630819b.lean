-- Prove2me | Theorems.hex_0e.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_isConeTangent_of_map_de65d630819b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_isConeTangent_of_map_de65d630819b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:24:28.965225+00:00
-- url     : https://prove2.me/theorems/0e5ad45a-8a85-5300-b691-2ef8d0d10d65
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback is Cone Tangent of map de65d630819b: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback is Cone Tangent of ma
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback is Cone Tangent of map de65d630819b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback is Cone Tangent of map de65d630819b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L131-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L131-L144

import Mathlib
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b6.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_isConeTangent_of_map_de65d630819b {P0 P : Ideal (MRing ι)} (hP0 : P0 ≤ P) {e : ℕ}
    {γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ} {y : Fin e → ℂ} (hγ : AnalyticAt ℂ γ y)
    (hpts : ∀ᶠ y' in 𝓝 y, γ y' ∈ mcPts P) (ξ : Fin e → ℂ) :
    IsConeTangent (Int.castRingHom ℂ) P0 (γ y) (fderiv ℂ γ y ξ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionPullback».«isConeTangent_of_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_isConeTangent_of_map_de65d630819b
