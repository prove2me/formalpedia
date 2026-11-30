-- Prove2me | solution 1 for PaperI.Sanity.empty_fracPackingNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:08:00.962232+00:00
-- url     : https://prove2.me/submissions/ce89552d-35bb-4a64-818c-bf70ba046de5

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
public import Theorems.hex_2c.hex_1f.Thm_PaperI_Sanity_fracPackingNumber_eq_zero_of_cliqueFinset_eq_empty

set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution : fracPackingNumber (⊥ : SimpleGraph (Fin 2)) = 0 :=
  fracPackingNumber_eq_zero_of_cliqueFinset_eq_empty _ (by decide)
end PaperI.Sanity
