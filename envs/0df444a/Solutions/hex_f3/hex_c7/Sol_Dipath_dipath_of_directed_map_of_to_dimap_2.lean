-- Prove2me | solution 2 for Dipath.dipath_of_directed_map_of_to_dimap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:31.682484+00:00
-- url     : https://prove2.me/submissions/660b5db7-b8cf-4104-bd91-696c9a039642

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
theorem solution (γ : Dipath x y) :
  Dipath.of_directedMap (γ.toDirectedMap) = γ.cast γ.source' γ.target' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
