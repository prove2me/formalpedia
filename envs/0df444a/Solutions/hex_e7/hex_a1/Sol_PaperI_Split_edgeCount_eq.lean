-- Prove2me | solution 1 for PaperI.Split.edgeCount_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:53:30.863601+00:00
-- url     : https://prove2.me/submissions/aeeba806-f452-40cd-8bce-7f14aa343a89

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_27.hex_c2.Thm_PaperI_Split_degree_sum_eq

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
    (G.edgeCount : ℝ) = (Nat.choose G.p 2 : ℝ) + (G.bge2 : ℝ) + (G.b1 : ℝ) := by
  have h := G.degree_sum_eq
  unfold edgeCount
  push_cast [h]
  ring
end PaperI.Split
