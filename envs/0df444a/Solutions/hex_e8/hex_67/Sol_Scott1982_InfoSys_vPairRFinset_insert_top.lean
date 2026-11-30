-- Prove2me | solution 1 for Scott1982.InfoSys.vPairRFinset_insert_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:28:54.063479+00:00
-- url     : https://prove2.me/submissions/2eb2d0fa-8cdc-4579-9cc3-337ae7146624

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
attribute [local simp] Scott1982.Constructive.mem_funion



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
namespace Scott1982.InfoSys
theorem _root_.solution (u : Finset VToken) :
    vPairRFinset (insert (.top : VToken) u) = vPairRFinset u := by
  ext t; simp only [mem_vPairRFinset, Finset.mem_insert]
  constructor
  · rintro (h | h); exacts [False.elim (nomatch h), h]
  · exact Or.inr
end Scott1982.InfoSys
