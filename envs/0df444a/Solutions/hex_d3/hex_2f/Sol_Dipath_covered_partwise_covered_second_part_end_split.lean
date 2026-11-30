-- Prove2me | solution 1 for Dipath.covered_partwise.covered_second_part_end_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:35:45.240543+00:00
-- url     : https://prove2.me/submissions/15367c47-3a56-4ace-a529-eb74e9462c8b

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_42.hex_c5.Thm_Dipath_covered_partwise_covered_partwise_second_part_d

set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open covered
open Dipath.covered_partwise
namespace Dipath.covered_partwise
theorem _root_.solution (hX : X₀ ∪ X₁ = Set.univ) {n : ℕ} {x₀ x₁ : X}
  {γ : Dipath x₀ x₁} (hγ : covered_partwise hX γ n.succ) :
    covered hX (SplitDipath.SecondPart γ $ Fraction (Nat.succ_pos n.succ) (Nat.le_succ n.succ)) := by
  have := covered_partwise_second_part_d hX (Nat.lt_succ_self n.succ) hγ
  rw [Nat.sub_self n.succ] at this
  exact this
end Dipath.covered_partwise
