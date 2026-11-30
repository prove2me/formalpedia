-- Prove2me | solution 1 for SplitProperties.second_part_of_second_part
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:28:48.12175+00:00
-- url     : https://prove2.me/submissions/e7d2895d-7044-49e5-afde-06da73cae02c

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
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
import Theorems.hex_2a.hex_5e.Thm_FractionEqualities_one_sub_frac
import Theorems.hex_82.hex_8f.Thm_FractionEqualities_one_sub_inverse_of_add_one
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_d8.hex_ce.Thm_P2M_FractionEqualities_frac_cancel__32b40195060e
import Theorems.hex_6e.hex_5a.Thm_unitIAux_zero_le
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
namespace SplitProperties
theorem _root_.solution (γ : Dipath x₀ x₁) {n k : ℕ} (hkn : k < n) :
  SecondPart
    (SecondPart γ (Fraction.ofPos (Nat.succ_pos n.succ))) -- 1/(n+2)
    (Fraction (Nat.succ_pos n) (le_of_lt $ Nat.succ_lt_succ hkn)) -- (k+1)/(n+1)
  =
  (
    SecondPart γ (Fraction (Nat.succ_pos n.succ) (le_of_lt $ Nat.succ_lt_succ (Nat.succ_lt_succ hkn))) -- (k+2)/(n+2)
  ).cast
    (show γ _ = γ _ by
      congr 1
      apply Subtype.ext
      simp only [Fraction.Fraction_coe, Fraction.ofPos_coe, unitInterval.coe_symm_eq,
        Nat.cast_succ, Nat.cast_zero, Nat.cast_one]
      have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
      have hn1 : (n : ℝ) + 1 ≠ 0 := ne_of_gt (add_pos (Nat.cast_pos.mpr hn) one_pos)
      have hn2 : (n : ℝ) + 2 ≠ 0 := ne_of_gt (by positivity)
      field_simp [hn1, hn2]
      ring
    )
    rfl := by
  ext x
  show γ _ = γ _
  congr 1
  simp
  have : (n : ℝ) > 0 := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hkn)
  -- Rewrite left side to ... / (n+1+1)
  rw [← one_div]
  rw [FractionEqualities.one_sub_inverse_of_add_one _]
  rw [FractionEqualities.one_sub_frac]
  rw [FractionEqualities.one_sub_frac]
  rw [mul_comm (((n : ℝ) - ↑k) / _) (x : ℝ)]
  rw [mul_div]
  rw [← add_div]
  rw [FractionEqualities.frac_cancel']
  rw [← add_div]
  -- Rewrite right side to ... / (n+1+1)
  rw [mul_comm _ (x : ℝ)]
  rw [mul_div]
  rw [← add_div]
  -- Show that numerators are equal
  congr 1
  ring
  repeat { linarith }
end SplitProperties
