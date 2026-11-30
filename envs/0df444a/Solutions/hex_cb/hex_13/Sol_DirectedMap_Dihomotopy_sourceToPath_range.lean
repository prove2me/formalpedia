-- Prove2me | solution 1 for DirectedMap.Dihomotopy.sourceToPath_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:55:05.906783+00:00
-- url     : https://prove2.me/submissions/c0e78ddd-8652-4f24-b564-8e83c8e8f935

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
import Theorems.hex_c4.hex_23.Thm_DirectedMap_Dihomotopy_sourceToPath_apply
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext


set_option autoImplicit true
universe u
open DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {x y : X} (γ : Dipath x y)
namespace DirectedMap.Dihomotopy
theorem _root_.solution : Set.range (SourceToPath γ) = Set.range γ := by
  ext z
  constructor
  · intro ⟨t, ht⟩
    use min t.1 t.2
    rw [←ht]
    exact (sourceToPath_apply γ t.1 t.2).symm
  · intro ⟨t, ht⟩
    use (t, t)
    rw [←ht, sourceToPath_apply]
    exact congr_arg γ (min_self t)
end DirectedMap.Dihomotopy
