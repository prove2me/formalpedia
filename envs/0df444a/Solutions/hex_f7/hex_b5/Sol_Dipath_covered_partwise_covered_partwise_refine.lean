-- Prove2me | solution 1 for Dipath.covered_partwise.covered_partwise_refine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:35:56.303051+00:00
-- url     : https://prove2.me/submissions/94231a9e-8a09-4477-9189-6104ce321d2d

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_7e.hex_0a.Thm_Dipath_covered_partwise_covered_partwise_of_covered
import Theorems.hex_14.hex_c7.Thm_Dipath_covered_partwise_covered_partwise_of_parts

set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open covered
open Dipath.covered_partwise
namespace Dipath.covered_partwise
theorem _root_.solution (hX : X₀ ∪ X₁ = Set.univ) (n k : ℕ) :
    Π {x₀ x₁ : X} {γ : Dipath x₀ x₁}, covered_partwise hX γ n → covered_partwise hX  γ ((n + 1) * (k + 1) - 1) := by
  induction n
  case zero =>
    intros x₀ x₁ γ hγ
    exact covered_partwise_of_covered ((0+1)*(k+1)-1) hγ

  case succ n ih =>
    rintro x₀ x₁ γ ⟨hγ_cov_first, hγ_split_cov_second⟩
    apply covered_partwise_of_parts hX (Nat.succ_pos n) (Nat.succ_pos k)
    constructor
    · exact covered_partwise_of_covered k hγ_cov_first
    · convert ih hγ_split_cov_second
end Dipath.covered_partwise
