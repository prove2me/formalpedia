-- Prove2me | solution 1 for Dipath.Dihomotopy.range_left_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:34:23.086238+00:00
-- url     : https://prove2.me/submissions/98940b7b-f2be-4fc6-9325-b331b48fa00f

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover

set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open Dipath
open Dipath.Dihomotopy
variable {X : dTopCat} {X₀ X₁ : Set X} {x y : X} {γ₁ γ₂ : Dipath x y}
namespace Dipath.Dihomotopy
theorem _root_.solution (F : Dihomotopy γ₁ γ₂) : range γ₁ ⊆ range F :=
  fun _ ⟨t, ht⟩ => ⟨(0 , t), ht ▸ F.map_zero_left t⟩
end Dipath.Dihomotopy
