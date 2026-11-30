-- Prove2me | solution 1 for PaperI.Split.not_triIn_of_edge_not_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:53:51.683047+00:00
-- url     : https://prove2.me/submissions/6be9b0ef-704c-4f7c-a7ee-aedd2c696fe5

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
theorem _root_.solution (S : Finset (Fin G.p)) (e : CliqueEdge G)
    (he : ¬ (e.val.1 ∈ S ∧ e.val.2 ∈ S)) (t : CliqueTri G)
    (ht : edgeMem G (Sum.inl e) (Sum.inl t)) :
    ¬ (t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S) := by
  intro h; rcases ht with ( ht | ht | ht ) <;> simp_all +decide ;
end PaperI.Split
