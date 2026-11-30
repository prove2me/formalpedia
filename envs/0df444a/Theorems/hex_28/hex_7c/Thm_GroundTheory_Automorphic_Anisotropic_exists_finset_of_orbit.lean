-- Prove2me | Theorems.hex_28.hex_7c.Thm_GroundTheory_Automorphic_Anisotropic_exists_finset_of_orbit
-- name    : GroundTheory.Automorphic.Anisotropic.exists_finset_of_orbit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:19:17.788372+00:00
-- url     : https://prove2.me/theorems/287c18ef-814e-510c-8b18-5ae7fabd8762
-- title:
--   Anisotropic: exists finset of orbit
-- statement:
--   The Anisotropic construction uses the exists finset of orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicOrbit.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicOrbit.lean#L18-L35

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {𝒢 W : Type*} [Group 𝒢]

theorem GroundTheory.Automorphic.Anisotropic.exists_finset_of_orbit (Φ : 𝒢 → W) (G Γ : Subgroup 𝒢)
    (hΦ : ∀ g g', Φ g = Φ g' ↔ g⁻¹ * g' ∈ G) (C : Set 𝒢)
    (hfin : (Φ '' C ∩ Φ '' (Γ : Set 𝒢)).Finite) :
    ∃ T : Finset 𝒢, (∀ δ ∈ T, δ ∈ Γ) ∧ ∀ g ∈ G, ∀ γ ∈ Γ, ∀ c ∈ C, g = γ * c →
      ∃ δ ∈ T, γ * δ ∈ G ∧ δ⁻¹ * c ∈ G := by sorry
