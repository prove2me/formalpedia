-- Prove2me | solution 1 for DirectedMap.Dihomotopy.coveredPartwise_second_vpart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:35:49.127503+00:00
-- url     : https://prove2.me/submissions/262d68e4-aae2-45ae-8e8e-4293f7fa0cc2

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_85.hex_ff.Thm_DirectedMap_Dihomotopy_spv_subrectangle

set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {x y : X} {γ₁ γ₂ : Dipath x y} {F : Dipath.Dihomotopy γ₁ γ₂}
  {hX : X₀ ∪ X₁ = univ} {n m : ℕ} (hF : coveredPartwise hX F.toDihomotopy n.succ m) :
    coveredPartwise hX (SplitDihomotopy.SecondPartVerticallyDihomotopy F
      (Fraction.ofPos (Nat.succ_pos n.succ))).toDihomotopy n m := by
  unfold coveredPartwise at hF
  unfold coveredPartwise
  intros i j hi hj
  cases (hF i.succ j (Nat.succ_lt_succ hi) hj)
  case inl h => left; exact subset_trans (spv_subrectangle _ _) h
  case inr h => right; exact subset_trans (spv_subrectangle _ _) h
end DirectedMap.Dihomotopy
