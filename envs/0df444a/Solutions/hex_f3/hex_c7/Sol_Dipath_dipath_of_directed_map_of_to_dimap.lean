-- Prove2me | solution 1 for Dipath.dipath_of_directed_map_of_to_dimap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:21:47.318856+00:00
-- url     : https://prove2.me/submissions/5c8f04a6-c455-48da-a2d8-65946e4489e9

import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_4d.hex_06.Def_Lean4_dipath
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext


set_option autoImplicit true
noncomputable section
open DirectedMap Set
open scoped unitInterval
universe u
variable {X : Type u} [DirectedSpace X] {x y z : X}
open Dipath
variable (γ : Dipath x y)
namespace Dipath
theorem _root_.solution (γ : Dipath x y) :
  Dipath.of_directedMap (γ.toDirectedMap) = γ.cast γ.source' γ.target' := by {ext t; rfl }
end Dipath
