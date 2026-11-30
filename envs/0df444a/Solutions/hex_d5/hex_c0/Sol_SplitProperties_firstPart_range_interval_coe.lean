-- Prove2me | solution 1 for SplitProperties.firstPart_range_interval_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:27:51.200841+00:00
-- url     : https://prove2.me/submissions/2d5f1a48-47d2-4cdc-b72e-55e379962744

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Theorems.hex_b8.hex_28.Thm_SplitProperties_firstPart_range_interval
import Theorems.hex_58.hex_a3.Thm_Dipath_image_extend_eq_image
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties
namespace SplitProperties
theorem _root_.solution (γ : Dipath x₀ x₁) {n : ℕ} (h : 0 < n):
    range (FirstPart γ (Fraction.ofPos h)) = γ.extend ''  Icc 0 (1/(↑n)) := by
  rw [firstPart_range_interval γ h, ←Dipath.image_extend_eq_image, Fraction.ofPos_coe]
  rfl
end SplitProperties
