-- Prove2me | solution 1 for Dipath.Dihomotopy.covered_right_of_covered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:36:25.289968+00:00
-- url     : https://prove2.me/submissions/42a55207-1c72-45ba-9d91-5c11dc0fd549

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_12.hex_32.Thm_Dipath_Dihomotopy_range_right_subset

set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open Dipath
open Dipath.Dihomotopy
variable {X : dTopCat} {X₀ X₁ : Set X} {x y : X} {γ₁ γ₂ : Dipath x y}
namespace Dipath.Dihomotopy
theorem _root_.solution {F : Dihomotopy γ₁ γ₂} {hX : X₀ ∪ X₁ = univ} (hF : covered hX F) :
    Dipath.covered hX γ₂ :=
  Or.elim hF
    (fun hF => Or.inl (subset_trans (range_right_subset F) hF))
    (fun hF => Or.inr (subset_trans (range_right_subset F) hF))
end Dipath.Dihomotopy
