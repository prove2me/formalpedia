-- Prove2me | solution 1 for PaperI.Split.residual_of_mem_Hi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:47:40.049157+00:00
-- url     : https://prove2.me/submissions/f9e2087d-d054-424e-b7da-1478195e4ade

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
theorem _root_.solution (e : CliqueEdge G) (he : e ∈ Hi G) : residual G e = 0 := by
  have h1 : (1 : ℝ) ≤ kappa G e := by simpa [Hi] using he
  simp only [residual]
  exact max_eq_right (by linarith)
end PaperI.Split
