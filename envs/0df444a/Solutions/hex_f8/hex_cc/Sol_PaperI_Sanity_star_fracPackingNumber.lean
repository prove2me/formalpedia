-- Prove2me | solution 1 for PaperI.Sanity.star_fracPackingNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:09:34.05869+00:00
-- url     : https://prove2.me/submissions/66cea162-e612-4d22-8d80-f3664dfe5da2

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
public import Theorems.hex_2c.hex_1f.Thm_PaperI_Sanity_fracPackingNumber_eq_zero_of_cliqueFinset_eq_empty
public import Theorems.hex_97.hex_74.Thm_PaperI_Sanity_star_cliqueFinset

set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution : fracPackingNumber star = 0 :=
  fracPackingNumber_eq_zero_of_cliqueFinset_eq_empty _ star_cliqueFinset
end PaperI.Sanity
