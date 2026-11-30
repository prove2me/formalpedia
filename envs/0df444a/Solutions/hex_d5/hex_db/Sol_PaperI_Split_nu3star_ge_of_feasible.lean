-- Prove2me | solution 1 for PaperI.Split.nu3star_ge_of_feasible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:55:59.551492+00:00
-- url     : https://prove2.me/submissions/3e61cb6a-1efa-4f0c-ae33-786fff945de2

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_be.hex_c8.Thm_PaperI_Split_packingValues_bddAbove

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
theorem _root_.solution {w : Triangle G → ℝ} (hw : FeasiblePacking G w) :
    (∑ T, w T) ≤ nu3star G :=
  le_csSup (packingValues_bddAbove G) ⟨w, hw, rfl⟩
end PaperI.Split
