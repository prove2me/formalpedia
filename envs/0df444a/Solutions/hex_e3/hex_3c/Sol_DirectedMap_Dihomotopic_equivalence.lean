-- Prove2me | solution 1 for DirectedMap.Dihomotopic.equivalence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:26:16.210201+00:00
-- url     : https://prove2.me/submissions/c8b40c2f-c9a2-44f9-91c2-391bbab0f09c

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_1c.hex_bc.Def_Lean4_stretch_path
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy

set_option autoImplicit true
noncomputable section
open DirectedMap
open DirectedMap DirectedUnitInterval
open unitIAux
open scoped unitInterval
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [DirectedSpace X] [DirectedSpace Y] [DirectedSpace Z]
open DirectedMap.Dihomotopic
namespace DirectedMap.Dihomotopic
theorem _root_.solution : Equivalence (@Dihomotopic X Y _ _) := by apply Relation.EqvGen.is_equivalence
end DirectedMap.Dihomotopic
