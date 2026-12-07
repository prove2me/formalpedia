-- Prove2me | solution 2 for DirectedMap.Dihomotopy.sourceToPath_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:32:22.713817+00:00
-- url     : https://prove2.me/submissions/c71d76f5-77bd-4e27-a147-f4746be1e989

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
theorem solution (s t : I) : SourceToPath γ (s, t) = γ (min s t) := by 
  rfl
