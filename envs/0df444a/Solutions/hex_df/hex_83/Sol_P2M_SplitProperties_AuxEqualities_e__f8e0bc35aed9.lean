-- Prove2me | solution 1 for P2M_SplitProperties_AuxEqualities_e__f8e0bc35aed9
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:25:35.668638+00:00
-- url     : https://prove2.me/submissions/8ecec111-427d-404c-a0a5-acb9c0bb69bc

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Theorems.hex_80.hex_a4.Thm_P2M_SplitProperties_AuxEqualities_h__5ccbe1f78de3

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
theorem _root_.solution (n : ℕ) :
    (1 - (n + 1 + (n + 1) + 1 + 1 : ℝ)⁻¹) =
    (↑n + ↑n + 1 + 1 + 1) / (↑n + ↑n + 1 + 1 + 1 + 1) := by
  nth_rewrite 1 [←div_self (ne_of_gt (h₄ n))]
  ring_nf
end SplitProperties.AuxEqualities
