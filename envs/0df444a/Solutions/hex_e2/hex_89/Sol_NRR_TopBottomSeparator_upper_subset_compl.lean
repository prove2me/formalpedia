-- Prove2me | solution 1 for NRR.TopBottomSeparator.upper_subset_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:53:56.55728+00:00
-- url     : https://prove2.me/submissions/3e28e39f-0b62-434e-ae4e-e0ffb913c9f9

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) :
    S.upper ⊆ S.carrierᶜ := by
  rw [S.compl_eq]
  exact Set.subset_union_right
end NRR.TopBottomSeparator
