-- Prove2me | solution 1 for DirectedMap.Dihomotopy.sourceToPath_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:54:30.105754+00:00
-- url     : https://prove2.me/submissions/c8c64080-c4b8-4b0b-af3a-9697a602d8c5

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
theorem _root_.solution (s t : I) : SourceToPath γ (s, t) = γ (min s t) := rfl
end DirectedMap.Dihomotopy
