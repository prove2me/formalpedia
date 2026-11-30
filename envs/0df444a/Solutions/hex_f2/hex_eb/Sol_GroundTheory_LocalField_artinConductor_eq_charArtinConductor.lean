-- Prove2me | solution 1 for GroundTheory.LocalField.artinConductor_eq_charArtinConductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:16:31.932131+00:00
-- url     : https://prove2.me/submissions/35227a27-5af2-4c42-a1bc-53d4f0d64162

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Theorems.hex_69.hex_82.Thm_GroundTheory_LocalField_codim_invariants_eq
import Theorems.hex_b0.hex_e6.Thm_GroundTheory_LocalField_card_filter_mem_lowerRamificationGroup
import Theorems.hex_85.hex_56.Thm_GroundTheory_LocalField_artinConductor_eq_sum
import Theorems.hex_bc.hex_06.Thm_GroundTheory_LocalField_charArtinConductor_eq_sum_lowerIndex
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_73.hex_99.Thm_GroundTheory_LocalField_exists_lowerRamificationGroup_eq_bot
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GroundTheory.LocalField
theorem _root_.solution [IsGalois K L] (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    (artinConductor ρ : ℂ) = charArtinConductor K L ρ.character := by
  classical
  obtain ⟨N, hN⟩ := exists_lowerRamificationGroup_eq_bot K L
  have hN' : lowerRamificationGroup K L (N : ℕ) = ⊥ := hN N le_rfl
  have he : (Nat.card (lowerRamificationGroup K L 0) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hterm : ∀ i : ℕ,
      (((Nat.card (lowerRamificationGroup K L i) / Nat.card (lowerRamificationGroup K L 0) : ℚ) *
        ((finrank ℂ V - finrank ℂ (invariants (ρ.comp (lowerRamificationGroup K L i).subtype)) : ℕ) : ℚ)
          : ℚ) : ℂ) =
      (Nat.card (lowerRamificationGroup K L 0) : ℂ)⁻¹ * ∑ σ : L ≃ₐ[K] L,
        if σ ∈ lowerRamificationGroup K L i then ρ.character 1 - ρ.character σ else 0 := by
    intro i
    have hc := codim_invariants_eq (ρ.comp (lowerRamificationGroup K L i).subtype)
    have hci : (Nat.card (lowerRamificationGroup K L i) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hsum : ∑ h : lowerRamificationGroup K L i,
        (Representation.character (ρ.comp (lowerRamificationGroup K L i).subtype) 1 -
          Representation.character (ρ.comp (lowerRamificationGroup K L i).subtype) h) =
        ∑ σ : L ≃ₐ[K] L,
          if σ ∈ lowerRamificationGroup K L i then ρ.character 1 - ρ.character σ else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) (fun σ ↦ ρ.character 1 - ρ.character σ)).symm
    push_cast
    rw [hc, hsum]
    field_simp
  rw [artinConductor_eq_sum ρ hN', Rat.cast_sum, Finset.sum_congr rfl fun i _ ↦ hterm i,
    ← Finset.mul_sum, Finset.sum_comm, charArtinConductor_eq_sum_lowerIndex]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  by_cases hσ : σ = 1
  · subst hσ
    simp
  · rw [card_filter_mem_lowerRamificationGroup hN' hσ]
end GroundTheory.LocalField
