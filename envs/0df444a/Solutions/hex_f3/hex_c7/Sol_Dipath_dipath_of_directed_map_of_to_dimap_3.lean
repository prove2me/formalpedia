-- Prove2me | solution 3 for Dipath.dipath_of_directed_map_of_to_dimap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:33:19.186277+00:00
-- url     : https://prove2.me/submissions/e70212ea-4687-4e50-b113-f51edb3adf56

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
  | (try unfold Dipath.of_directedMap; try unfold toDirectedMap; try unfold cast; first | rfl | ring | abel | norm_num | simp_all | grind)
