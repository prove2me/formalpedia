-- Prove2me | solution 1 for P2M_SplitProperties_AuxEqualities_e__df5b1ff79cbc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:25:24.313842+00:00
-- url     : https://prove2.me/submissions/b4213b1c-c46f-433e-8565-2eb9b0f587d7

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Theorems.hex_26.hex_a1.Thm_P2M_SplitProperties_AuxEqualities_h__748c6d683cb0
import Theorems.hex_fe.hex_55.Thm_P2M_SplitProperties_AuxEqualities_h__fce74eae1217
import Theorems.hex_cd.hex_0a.Thm_div_add_div_same


set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties
variable {x₂ : X}
open SplitProperties.AuxEqualities
namespace SplitProperties.AuxEqualities
theorem _root_.solution (n : ℕ) (r : ℝ) :
    2 * (r / (n + n + 1 + 1 + 1 + 1 : ℝ) + ((n : ℝ) + 1 + (↑n + 1) + 1 + 1)⁻¹) =
    (r + 1) / (↑n + 1 + 1) := by
  rw [h₈]
  rw [← one_div]
  rw [div_add_div_same]
  rw [h₅]
  rw [mul_div]
  rw [mul_comm]
  rw [← mul_div]
  rw [div_mul_eq_div_div]
  rw [div_self (show (2 : ℝ) ≠ 0 by norm_num)]
  ring
end SplitProperties.AuxEqualities
