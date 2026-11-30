-- Prove2me | solution 1 for PaperI.Split.n_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:43:36.025933+00:00
-- url     : https://prove2.me/submissions/c07fcfa7-df59-448e-8851-8dd0810bc72c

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
theorem _root_.solution : G.n = G.p + Fintype.card G.ι := rfl
end PaperI.Split
