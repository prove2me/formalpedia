-- Prove2me | solution 1 for PaperI.Split.triangle_has_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:50:47.542183+00:00
-- url     : https://prove2.me/submissions/cb569baa-fad1-4d03-a571-78eeda016fa5

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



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
theorem _root_.solution (T : Triangle G) : ∃ e : Edge G, edgeMem G e T := by
  rcases T with ⟨⟨a, b, c⟩, hab, hbc⟩ | ⟨⟨v, x, y⟩, hxy, hx, hy⟩
  · exact ⟨Sum.inl ⟨(a, b), hab⟩, by simp [edgeMem]⟩
  · exact ⟨Sum.inl ⟨(x, y), hxy⟩, by simp [edgeMem]⟩
end PaperI.Split
