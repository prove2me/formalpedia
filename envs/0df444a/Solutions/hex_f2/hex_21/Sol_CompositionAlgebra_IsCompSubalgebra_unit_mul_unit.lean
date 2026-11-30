-- Prove2me | solution 1 for CompositionAlgebra.IsCompSubalgebra.unit_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:42:35.153423+00:00
-- url     : https://prove2.me/submissions/1830b848-c37d-4a87-8c7f-96754325a088

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Theorems.hex_21.hex_e6.Thm_CompositionAlgebra_mul_mul_cstar_polar
import Theorems.hex_91.hex_b9.Thm_CompositionAlgebra_IsCompSubalgebra_isPure_unit
import Theorems.hex_09.hex_02.Thm_CompositionAlgebra_IsCompSubalgebra_unit_sq
import Theorems.hex_8a.hex_b9.Thm_CompositionAlgebra_IsCompSubalgebra_isPure_mul_unit
import Theorems.hex_51.hex_3a.Thm_CompositionAlgebra_IsCompSubalgebra_mul_mul_unit
import Theorems.hex_69.hex_68.Thm_CompositionAlgebra_IsCompSubalgebra_ip_unit_mul_unit
import Theorems.hex_ad.hex_09.Thm_CompositionAlgebra_cstar_apply
import Theorems.hex_22.hex_54.Thm_CompositionAlgebra_cstar_cstar
import Theorems.hex_85.hex_83.Thm_CompositionAlgebra_cstar_of_pure
import Theorems.hex_3b.hex_de.Thm_CompositionAlgebra_cstar_one
import Theorems.hex_c1.hex_84.Thm_CompositionAlgebra_cstar_zero
import Theorems.hex_1b.hex_9b.Thm_CompositionAlgebra_ip_add_left
import Theorems.hex_1b.hex_c2.Thm_CompositionAlgebra_ip_add_right
import Theorems.hex_40.hex_f6.Thm_CompositionAlgebra_ip_neg_left
import Theorems.hex_3a.hex_bd.Thm_CompositionAlgebra_ip_neg_right
import Theorems.hex_6b.hex_9e.Thm_CompositionAlgebra_ip_one_one
import Theorems.hex_48.hex_54.Thm_CompositionAlgebra_ip_smul_left
import Theorems.hex_54.hex_8b.Thm_CompositionAlgebra_ip_smul_right
import Theorems.hex_0d.hex_14.Thm_CompositionAlgebra_ip_sub_left
import Theorems.hex_9a.hex_c5.Thm_CompositionAlgebra_ip_sub_right
import Theorems.hex_97.hex_37.Thm_CompositionAlgebra_ip_symm
import Theorems.hex_d5.hex_5e.Thm_CompositionAlgebra_ip_zero_left
import Theorems.hex_9a.hex_29.Thm_CompositionAlgebra_ip_zero_right
import Theorems.hex_14.hex_b7.Thm_CompositionAlgebra_nf_neg
import Theorems.hex_29.hex_29.Thm_CompositionAlgebra_right_alternative
attribute [local simp] CompositionAlgebra.cstar_cstar
attribute [local simp] CompositionAlgebra.cstar_one
attribute [local simp] CompositionAlgebra.cstar_zero
attribute [local simp] CompositionAlgebra.ip_add_left
attribute [local simp] CompositionAlgebra.ip_add_right
attribute [local simp] CompositionAlgebra.ip_neg_left
attribute [local simp] CompositionAlgebra.ip_neg_right
attribute [local simp] CompositionAlgebra.ip_one_one
attribute [local simp] CompositionAlgebra.ip_smul_left
attribute [local simp] CompositionAlgebra.ip_smul_right
attribute [local simp] CompositionAlgebra.ip_sub_left
attribute [local simp] CompositionAlgebra.ip_sub_right
attribute [local simp] CompositionAlgebra.ip_zero_left
attribute [local simp] CompositionAlgebra.ip_zero_right
attribute [local simp] CompositionAlgebra.nf_neg



set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA hu
include hnu
omit hnu
include hnu
namespace CompositionAlgebra.IsCompSubalgebra
theorem _root_.solution {a : C} (ha : a ∈ A) {b : C} (hb : b ∈ A) :
    (a * u) * (b * u) = -(cstar b * a) := by
  have h := mul_mul_cstar_polar (C := C) u (b * u) a
  rw [ip_unit_mul_unit hnu b, cstar_of_pure (hA.isPure_mul_unit hu hb),
    cstar_of_pure (hA.isPure_unit hu), hA.mul_mul_unit hu ha hb] at h
  have hsq : ((b * a) * u) * u = -(b * a) := by
    rw [right_alternative, hA.unit_sq hu hnu]
    simp
  rw [mul_neg, mul_neg, hsq] at h
  have hb' : cstar b * a = (2 * ip b 1) • a - b * a := by
    simp [cstar_apply, sub_mul, smul_mul_assoc]
  rw [hb', ip_symm b 1]
  linear_combination (norm := module) -h
end CompositionAlgebra.IsCompSubalgebra
