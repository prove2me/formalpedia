-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.qK_pow_eK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:47:47.930493+00:00
-- url     : https://prove2.me/submissions/80ef6d00-211c-45de-a975-a0a7cac9695b

import Definitions.hex_ea.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsC
import Definitions.hex_fa.hex_ff.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ModelF
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Theorems.hex_2f.hex_1a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_OK_quot_p
import Theorems.hex_e1.hex_23.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isDedekindDomain_OK
import Theorems.hex_2c.hex_28.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_span_singleton_OK_eq
import Theorems.hex_fb.hex_e5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_OK_quot_ker
import Theorems.hex_7c.hex_95.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_ker_resMap_eq_span
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_25.hex_a8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_vK_eq_one
import Theorems.hex_9c.hex_70.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_le_norm_iff_vK
import Theorems.hex_24.hex_71.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_le_one_iff_vK
import Theorems.hex_4a.hex_a2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vK_p
import Theorems.hex_3b.hex_d2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vK_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh ReciprocityTheory.Neutral.Cmp
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
attribute [local instance] zpAlgOK
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) : qK p K ^ eK p K = p ^ Module.finrank ℚ_[p] K := by
  obtain ⟨π, hπ⟩ := exists_vK_eq_one p K hK
  have hπ1 : (π : K) ∈ OK p K := (mem_OK_iff p K _).2 ((norm_le_one_iff_vK p K hK π).2 (by omega))
  have := isDedekindDomain_OK p K hK
  have hP := ker_resMap_eq_span p K hK hπ hπ1
  have hprime : (RingHom.ker (resMap p K)).IsPrime := RingHom.ker_isPrime _
  have hbot : RingHom.ker (resMap p K) ≠ ⊥ := by
    rw [hP, Ne, Ideal.span_singleton_eq_bot]
    exact fun h => π.ne_zero (congrArg Subtype.val h)
  have h1 := cardQuot_pow_of_prime (P := RingHom.ker (resMap p K)) hbot (i := eK p K)
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply, card_OK_quot_ker] at h1
  rw [← h1, ← card_OK_quot_p p K hK, hP, Ideal.span_singleton_pow]
  congr 2
  apply span_singleton_OK_eq
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h2 : vK p K (Units.mk0 (p : K) hp0) = eK p K := vK_p p K _ (by simp)
  have h3 : vK p K (π ^ eK p K) = eK p K := by rw [vK_pow, hπ, mul_one]
  have h4 := (norm_le_norm_iff_vK p K hK (π ^ eK p K) (Units.mk0 (p : K) hp0)).2 (by omega)
  have h5 := (norm_le_norm_iff_vK p K hK (Units.mk0 (p : K) hp0) (π ^ eK p K)).2 (by omega)
  exact le_antisymm (by simpa using h4) (by simpa using h5)
end ReciprocityTheory.DiscreteGroups.LocalClassField
