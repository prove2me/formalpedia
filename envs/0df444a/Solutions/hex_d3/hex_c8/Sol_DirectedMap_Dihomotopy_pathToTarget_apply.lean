-- Prove2me | solution 1 for DirectedMap.Dihomotopy.pathToTarget_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:54:30.576978+00:00
-- url     : https://prove2.me/submissions/9d1e33e6-2ace-4896-ae92-c16018017736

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
namespace DirectedMap.Dihomotopy
theorem _root_.solution (s t : I) : PathToTarget γ (s, t) = γ (max s t) := rfl
end DirectedMap.Dihomotopy
