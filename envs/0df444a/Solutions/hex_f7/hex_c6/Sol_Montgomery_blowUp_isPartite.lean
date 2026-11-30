-- Prove2me | solution 1 for Montgomery.blowUp_isPartite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:49:40.746643+00:00
-- url     : https://prove2.me/submissions/9b82ecd4-0130-46ee-aa4c-7cf4ec0ba6f9

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution : IsPartite (blowUp G r) Prod.snd := fun _ _ h => h.1
end Montgomery
