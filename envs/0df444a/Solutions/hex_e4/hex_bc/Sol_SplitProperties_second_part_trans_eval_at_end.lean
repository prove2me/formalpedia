-- Prove2me | solution 1 for SplitProperties.second_part_trans_eval_at_end
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:28:53.236145+00:00
-- url     : https://prove2.me/submissions/1752305e-55a3-45b0-ae3e-c6e5acbbc244

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Theorems.hex_5e.hex_fd.Thm_P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
import Theorems.hex_3f.hex_30.Thm_P2M_SplitProperties_AuxEqualities_h__d99e40a37761
import Theorems.hex_80.hex_a4.Thm_P2M_SplitProperties_AuxEqualities_h__5ccbe1f78de3
import Theorems.hex_26.hex_a1.Thm_P2M_SplitProperties_AuxEqualities_h__748c6d683cb0
import Theorems.hex_9e.hex_50.Thm_P2M_SplitProperties_AuxEqualities_h__de571b179fd8
import Theorems.hex_fe.hex_55.Thm_P2M_SplitProperties_AuxEqualities_h__fce74eae1217
import Theorems.hex_df.hex_83.Thm_P2M_SplitProperties_AuxEqualities_e__f8e0bc35aed9
import Theorems.hex_e0.hex_8b.Thm_P2M_SplitProperties_AuxEqualities_e__df5b1ff79cbc
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_cd.hex_0a.Thm_div_add_div_same
attribute [local simp] DirectedMap.coe_coe
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_const
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.const_comp
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.prod_const_fst_apply
attribute [local simp] DirectedMap.prod_const_snd_apply
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties
variable {x₂ : X}
open AuxEqualities
namespace SplitProperties
theorem _root_.solution (γ₁: Dipath x₀ x₁) (γ₂ : Dipath x₁ x₂) (n : ℕ) :
    (SecondPart (γ₁.trans γ₂) $ Fraction.ofPos $ Nat.succ_pos (n.succ + n.succ).succ)
    (Fraction (Nat.succ_pos (n+n).succ.succ) (le_of_lt (Nat.lt_succ_self _)))
    = γ₂ (Fraction (Nat.succ_pos (n.succ)) (le_of_lt (Nat.lt_succ_self _))) := by
  rw [second_part_apply]
  rw [Dipath.trans_apply]
  have : (n : ℝ) + ↑n + 2 = ↑n + ↑n + 1 + 1 := by ring
  rw [dif_neg]
  · apply congr_arg
    simp
    apply Subtype.ext
    simp only [unitInterval.coe_symm_eq]
    rw [e₃]
    rw [mul_comm (_ / _) (_ / _)]
    rw [this]
    rw [div_mul_div_cancel₀ (h₇ n)]
    rw [e₅ n (↑n + ↑n + 1 + 1)]
    nth_rewrite 6 [←div_self (h₃ n)]
    field_simp [h₃ n]
    push_cast
    ring
  simp
  rw [e₃]
  rw [mul_comm]
  rw [this]
  rw [div_mul_div_cancel₀ (h₇ n)]
  rw [h₈]
  rw [← one_div (n + n + 1 + 1 + 1 + 1 : ℝ)]
  rw [div_add_div_same]
  apply (lt_div_iff₀ (h₄ n)).mpr
  rw [h₅]
  rw [←mul_assoc]
  norm_num
  linarith [h₂ n]
end SplitProperties
