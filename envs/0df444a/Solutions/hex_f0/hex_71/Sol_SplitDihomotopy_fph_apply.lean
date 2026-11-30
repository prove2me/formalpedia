-- Prove2me | solution 1 for SplitDihomotopy.fph_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:30:21.848134+00:00
-- url     : https://prove2.me/submissions/48ffb179-93bb-4395-8261-cafce9cea09c

import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy

set_option autoImplicit true
open DirectedMap
open scoped unitInterval
open SplitDihomotopy
variable {X : dTopCat}
namespace SplitDihomotopy
theorem _root_.solution {f g : D(I, X)} (F : Dihomotopy f g) (T s t : I) :
    FirstPartHorizontallyDihomotopy F T (s, t) = F (s, T * t) := by
  show F (s, DirectedFst T t) = F (s, _)
  rw [directedFst_apply]
  rfl
end SplitDihomotopy
