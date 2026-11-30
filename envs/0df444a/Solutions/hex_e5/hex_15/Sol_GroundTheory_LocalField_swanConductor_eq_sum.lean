-- Prove2me | solution 1 for GroundTheory.LocalField.swanConductor_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:49:25.262134+00:00
-- url     : https://prove2.me/submissions/b5c3f253-cba6-45de-956c-d48a2887d7c1

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Theorems.hex_b1.hex_59.Thm_GroundTheory_LocalField_invariants_comp_subtype_of_eq_bot
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_e8.hex_d0.Thm_GroundTheory_LocalField_lowerRamificationGroup_antitone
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
omit [FiniteDimensional ℂ V]
namespace GroundTheory.LocalField
theorem _root_.solution (ρ : Representation ℂ (L ≃ₐ[K] L) V) {N : ℕ}
    (hN : lowerRamificationGroup K L N = ⊥) :
    swanConductor ρ = ∑ i ∈ Finset.range N,
      (Nat.card (lowerRamificationGroup K L ((i + 1 : ℕ) : ℤ)) /
          Nat.card (lowerRamificationGroup K L 0) : ℚ) *
        ((finrank ℂ V -
          finrank ℂ (invariants (ρ.comp (lowerRamificationGroup K L ((i + 1 : ℕ) : ℤ)).subtype)) : ℕ)
            : ℚ) := by
  unfold swanConductor
  apply finsum_eq_sum_of_support_subset
  intro i hi
  rw [Function.mem_support] at hi
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  apply hi
  have hle : lowerRamificationGroup K L ((i + 1 : ℕ) : ℤ) ≤ lowerRamificationGroup K L N :=
    lowerRamificationGroup_antitone K L (by push_cast; omega)
  rw [invariants_comp_subtype_of_eq_bot ρ (eq_bot_iff.mpr (hN ▸ hle)), finrank_top, Nat.sub_self]
  simp
end GroundTheory.LocalField
