-- Prove2me | solution 1 for ThreeFlow.cut_card_moveEnd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:19:56.975511+00:00
-- url     : https://prove2.me/submissions/da6826ae-f2f1-4d8f-8a50-6362a7879c2e

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Theorems.hex_68.hex_de.Thm_ThreeFlow_agreeOff_moveEnd
public import Theorems.hex_38.hex_cd.Thm_ThreeFlow_cut_card_modify


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (e : E) (u w : V) (A : Finset V) :
    ((moveEnd M e u w).cut A).card + chi M A e = (M.cut A).card + chi (moveEnd M e u w) A e := by
  have h := cut_card_modify (agreeOff_moveEnd M e u w) A
  rwa [sum_singleton, sum_singleton] at h
end ThreeFlow
