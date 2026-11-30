-- Prove2me | solution 1 for PaperI.Split.Mr_set_bddBelow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:55:52.689604+00:00
-- url     : https://prove2.me/submissions/d16333da-68c3-4838-a40c-0e0c7da25cf7

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution :
    BddBelow {v : ℝ | ∃ x : CliqueEdge G → ℝ, (∀ e, 0 ≤ x e) ∧
      (∀ t : CliqueTri G,
        1 ≤ ∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)), x e) ∧
      v = ∑ e, residual G e * x e} := by
  exact ⟨ 0, by rintro v ⟨ x, hx, _, rfl ⟩ ; exact Finset.sum_nonneg fun e _ => mul_nonneg ( le_max_right _ _ ) ( hx e ) ⟩
end PaperI.Split
