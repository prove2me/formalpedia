-- Prove2me | Theorems.hex_2e.hex_f7.Thm_GlobalTheory_HerrClass_exists_pair
-- name    : GlobalTheory.HerrClass.exists_pair
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:08:54.828789+00:00
-- url     : https://prove2.me/theorems/2ef78bd9-8ec6-448f-a349-619b79678cdc
-- title:
--   Herr Class: exists pair
-- statement:
--   The Herr Class construction uses the exists pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceLocalLatticeRepresentationSpace.lean#L18-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceLocalLatticeRepresentationSpace.lean#L18-L131

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrClass
variable {O G Γ M D : Type} [CommRing O] [Group G] [CommGroup Γ] [AddCommGroup M] [Module O M]
  [AddCommGroup D] [Module O D]

theorem GlobalTheory.HerrClass.exists_pair (a : G → M →ₗ[O] M) (hmul : ∀ g h x, a (g * h) x = a g (a h x))
    (φ : M →ₗ[O] M) (hφ : ∀ g x, φ (a g x) = a g (φ x))
    (r : G →* Γ) (j : D →ₗ[O] M) (hj : Function.Injective j)
    (φD : D →ₗ[O] D) (γD : Γ → D →ₗ[O] D) (hjφ : ∀ x, j (φD x) = φ (j x))
    (hjγ : ∀ g x, j (γD (r g) x) = a g (j x))
    (deca : ∀ y, (∀ g, r g = 1 → a g y = y) → ∃ d, (∀ g, r g = 1 → a g d = d) ∧
      y - (φ d - d) ∈ LinearMap.range j)
    (decb : ∀ z, (∀ g, r g = 1 → a g z = z) → φ z - z ∈ LinearMap.range j → z ∈ LinearMap.range j)
    (Δ : Finset Γ) (hΔm : ∀ x ∈ Δ, ∀ y ∈ Δ, x * y ∈ Δ) (hΔi : ∀ x ∈ Δ, x⁻¹ ∈ Δ)
    (hl : ∀ δ ∈ Δ, ∃ g, r g = δ) (hu : IsUnit (Δ.card : O)) (γ : Γ) (hγ : ∃ g, r g = γ)
    (c : G → M) (hc : ∀ g h, c (g * h) = c g + a g (c h)) (hcφ : ∀ g, φ (c g) = c g)
    (b₀ : M) (hb₀ : ∀ g, r g = 1 → c g = a g b₀ - b₀) :
    ∃ (y z : D) (b : M), φ b - b = j y ∧ γD γ y - y = φD z - z ∧
      (∀ δ ∈ Δ, γD δ y = y ∧ γD δ z = z) ∧
      (∀ g, r g ∈ Δ → c g = -(a g b - b)) ∧ (∀ g, r g = γ → c g = j z - (a g b - b)) := by sorry
