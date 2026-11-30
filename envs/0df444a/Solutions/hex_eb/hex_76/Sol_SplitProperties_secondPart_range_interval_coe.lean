-- Prove2me | solution 1 for SplitProperties.secondPart_range_interval_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:27:28.667996+00:00
-- url     : https://prove2.me/submissions/300aeff1-6dd4-4533-b089-67f86d2f03d6

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Theorems.hex_fc.hex_49.Thm_SplitProperties_secondPart_range_interval
import Theorems.hex_58.hex_a3.Thm_Dipath_image_extend_eq_image


set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties
namespace SplitProperties
theorem _root_.solution (γ : Dipath x₀ x₁) {i n : ℕ} (hi : i < n) (hn : 0 < n):
    (SecondPart γ (Fraction.ofPos (Nat.succ_pos n))).extend '' Icc (↑i/↑n) ((↑i+1)/↑n) =
    γ.extend ''  Icc ((↑i+1)/(↑n+1)) ((↑i+1+1)/(↑n+1)) := by
  have := secondPart_range_interval γ hi hn
  rw [←Dipath.image_extend_eq_image] at this
  rw [←Dipath.image_extend_eq_image] at this
  convert this
  exact (Nat.cast_succ i).symm
  exact (Nat.cast_succ i).symm
  exact (Nat.cast_succ n).symm
  rw [←Nat.cast_succ i]
  rw [←Nat.cast_succ i.succ]
  exact (Nat.cast_succ n).symm
end SplitProperties
