-- Prove2me | solution 1 for PaperI.Split.b1_le_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:52:08.541604+00:00
-- url     : https://prove2.me/submissions/e549867e-e4ef-4d66-a57b-ca86416db01d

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
theorem _root_.solution : G.b1 ≤ Fintype.card G.ι := by
  simpa [Split.b1, Finset.card_univ] using
    Finset.card_filter_le (Finset.univ) (fun v => (G.N v).card = 1)
end PaperI.Split
