-- Prove2me | solution 1 for PaperI.Sanity.star_hind
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:06:47.181699+00:00
-- url     : https://prove2.me/submissions/625e3e38-defb-4ede-9463-0b3584228341

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity

set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution : ∀ a b : Fin 3, ¬ star.Adj (eStar (Sum.inr a)) (eStar (Sum.inr b)) := by
  decide
end PaperI.Sanity
