-- Prove2me | solution 1 for NRR.TopBottomSeparator.top_not_mem_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:57.887518+00:00
-- url     : https://prove2.me/submissions/e6e664c1-820c-49cb-b447-55ec6368d6ac

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Theorems.hex_9a.hex_3a.Thm_NRR_TopBottomSeparator_not_mem_carrier_of_mem_upper
import Theorems.hex_63.hex_7a.Thm_NRR_TopBottomSeparator_top_mem_upper

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) (x : X) :
    (x, SignedInterval.right) ∉ S.carrier :=
  S.not_mem_carrier_of_mem_upper (S.top_mem_upper x)
end NRR.TopBottomSeparator
