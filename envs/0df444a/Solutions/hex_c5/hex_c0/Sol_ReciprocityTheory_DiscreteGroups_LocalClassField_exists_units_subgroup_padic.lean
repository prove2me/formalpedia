-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_units_subgroup_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:23:57.614642+00:00
-- url     : https://prove2.me/submissions/3a5dd025-061b-4bdd-af6d-1c2de878491b

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_33.hex_6d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandD
import Definitions.hex_96.hex_84.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandE
import Theorems.hex_70.hex_60.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnitsFilt_exists_units_subgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (E : IntermediateField K (PadicAlgCl p))
    [FiniteDimensional K E] [IsGalois K E] : ∃ S : Subgroup Eˣ,
    (∀ (σ : E ≃ₐ[K] E) (u v : Eˣ), u ∈ S → (v : E) = σ u → v ∈ S) ∧
    (∀ u ∈ S, ‖((u : E) : PadicAlgCl p)‖ = 1) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ u : Eˣ, ‖((u : E) : PadicAlgCl p) - 1‖ < ε → u ∈ S) ∧
    (∀ u ∈ S, (∀ σ : E ≃ₐ[K] E, σ (u : E) = u) → ∃ v ∈ S, ∏ σ : E ≃ₐ[K] E, σ (v : E) = u) ∧
    ∀ σ₀ : E ≃ₐ[K] E, (∀ σ, σ ∈ Subgroup.zpowers σ₀) → ∀ u ∈ S, ∏ σ : E ≃ₐ[K] E, σ (u : E) = 1 →
      ∃ v ∈ S, σ₀ (v : E) = u * v := by
  have hnt : ∃ x : K, 1 < ‖x‖ := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm ℚ_[p]
    refine ⟨algebraMap ℚ_[p] K x, ?_⟩
    show 1 < ‖algebraMap ℚ_[p] (PadicAlgCl p) x‖
    rwa [norm_algebraMap']
  let _ : NontriviallyNormedField K := { (inferInstance : NormedField K) with non_trivial := hnt }
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  let _ : NormedAlgebra K E :=
    { (inferInstance : Algebra K E) with
      norm_smul_le := fun a x => le_of_eq (by
        show ‖(a : PadicAlgCl p) * (x : PadicAlgCl p)‖ = _
        rw [norm_mul]; rfl) }
  exact UnitsFilt.exists_units_subgroup (K := K) (L := E)
end ReciprocityTheory.DiscreteGroups.LocalClassField
