-- Prove2me | solution 2 for Dipath.cast_image
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:30:25.867473+00:00
-- url     : https://prove2.me/submissions/b1a58eae-1934-46c6-a2b0-5b8e826efb86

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
