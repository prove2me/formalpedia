-- Prove2me | solution 1 for PaperI.Split.q_le_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:51:53.708791+00:00
-- url     : https://prove2.me/submissions/7b99acab-17cc-480a-bc2c-30ac57dd556c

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
theorem _root_.solution : G.q ≤ Fintype.card G.ι := by
  simpa [Split.q, Finset.card_univ] using
    Finset.card_filter_le (Finset.univ) (fun v => 2 ≤ (G.N v).card)
end PaperI.Split
