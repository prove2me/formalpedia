-- Prove2me | solution 3 for DirectedMap.Dihomotopy.pathToTarget_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:29:13.017674+00:00
-- url     : https://prove2.me/submissions/486a98a3-63d3-4028-9e31-b6ce2ed1dd82

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
set_option autoImplicit true
universe u
open DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {x y : X} (γ : Dipath x y)
theorem solution (s t : I) : PathToTarget γ (s, t) = γ (max s t) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold PathToTarget; try unfold max; first | rfl | simp_all | ring | omega | grind | aesop)
