-- Prove2me | solution 1 for GalvinMultigraph.galvin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T02:26:06.171323+00:00
-- url     : https://prove2.me/submissions/108b8b6b-144c-494c-a7c4-7440fb045154

module
public import Definitions.hex_7a.hex_6c.Def_GalvinMultigraph_Gadget
public import Definitions.hex_b0.hex_a0.Def_GalvinLib_Galvin
public import Definitions.hex_f5.hex_f0.Def_GalvinMultigraph_Main
public import Theorems.hex_5d.hex_56.Thm_GalvinMultigraph_degreeA_le_maxDegree
public import Theorems.hex_a7.hex_fe.Thm_GalvinMultigraph_degreeB_le_maxDegree
public import Theorems.hex_91.hex_40.Thm_GalvinMultigraph_galvin_of_degree_bound

set_option autoImplicit true
@[expose] public section
public section
open GalvinMultigraph
open Finset
variable {A B E Color : Type*}
namespace GalvinMultigraph
theorem _root_.solution [Fintype A] [Fintype B] [Finite E]
    (a : E → A) (b : E → B) (L : E → Finset Color)
    (hL : ∀ e, maxDegree a b ≤ (L e).card) :
    ∃ c : E → Color, (∀ e, c e ∈ L e) ∧ Proper a b c :=
  galvin_of_degree_bound a b (maxDegree a b)
    (degreeA_le_maxDegree a b) (degreeB_le_maxDegree a b) L hL
end GalvinMultigraph
