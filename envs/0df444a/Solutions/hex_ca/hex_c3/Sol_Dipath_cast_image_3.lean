-- Prove2me | solution 3 for Dipath.cast_image
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:44:24.331775+00:00
-- url     : https://prove2.me/submissions/5b1a9748-8a3f-4bc4-b979-ef338c0441a1

import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_4d.hex_06.Def_Lean4_dipath
set_option autoImplicit true
noncomputable section
open DirectedMap Set
open scoped unitInterval
universe u
variable {X : Type u} [DirectedSpace X] {x y z : X}
open Dipath
variable (γ : Dipath x y)
theorem solution (γ : Dipath x y) {x' y'} (hx : x' = x) (hy : y' = y) (a b : ℝ) :
  (γ.cast hx hy).extend '' Icc a b = γ.extend '' Icc a b := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cast; try unfold extend; try unfold Icc; first | rfl | ring | abel | norm_num | simp_all | grind)
