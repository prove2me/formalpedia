-- Prove2me | solution 2 for DirectedMap.Dihomotopy.pathToTarget_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:32:22.179294+00:00
-- url     : https://prove2.me/submissions/0e4d8fd0-bc29-46f3-a030-096169eaa9e6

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
  rfl
