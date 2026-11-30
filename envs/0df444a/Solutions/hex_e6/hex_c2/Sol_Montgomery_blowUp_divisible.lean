-- Prove2me | solution 1 for Montgomery.blowUp_divisible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:18:17.36921+00:00
-- url     : https://prove2.me/submissions/f0fe01c7-d603-4832-9b0f-1e297a1abc46

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
public import Theorems.hex_75.hex_d6.Thm_Montgomery_card_nbrIn_blowUp

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution : Divisible (blowUp G r) Prod.snd := by
  rintro ⟨x, i⟩ j l hj hl
  rw [card_nbrIn_blowUp hj, card_nbrIn_blowUp hl]
end Montgomery
