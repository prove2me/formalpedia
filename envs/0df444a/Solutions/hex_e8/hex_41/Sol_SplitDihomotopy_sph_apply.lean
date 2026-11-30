-- Prove2me | solution 1 for SplitDihomotopy.sph_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:30:22.3256+00:00
-- url     : https://prove2.me/submissions/22e5f59e-3f99-424a-b5e0-d24dffc4b46e

import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Theorems.hex_55.hex_be.Thm_interp_left_mem_I


set_option autoImplicit true
open DirectedMap
open scoped unitInterval
open SplitDihomotopy
variable {X : dTopCat}
namespace SplitDihomotopy
theorem _root_.solution {f g : D(I, X)} (F : Dihomotopy f g) (T s t : I) :
    SecondPartHorizontallyDihomotopy F T (s, t) = F (s, ⟨_, interp_left_mem_I T t⟩) := by
  show F (s, DirectedSnd T t) = F (s, _)
  rw [directedSnd_apply]
end SplitDihomotopy
