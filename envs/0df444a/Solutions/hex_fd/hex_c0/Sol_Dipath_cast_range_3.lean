-- Prove2me | solution 3 for Dipath.cast_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:09:26.422953+00:00
-- url     : https://prove2.me/submissions/7ed36aca-ef77-42a1-9dc7-0fea9ca16e1a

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
theorem solution (γ : Dipath x y) {x' y'} (hx : x' = x) (hy : y' = y) :
  range (γ.cast hx hy) = range γ := by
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
  | (try unfold range; try unfold cast; first | rfl | ring | abel | norm_num | simp_all | grind)
