-- Prove2me | solution 1 for NRR.NiceMV.isCompact_zeroSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:36.092853+00:00
-- url     : https://prove2.me/submissions/9b063a29-3d37-425a-94b5-8f97811b0184

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Theorems.hex_33.hex_70.Thm_NRR_NiceMV_isClosed_zeroSet
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact


set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    [CompactSpace X] (φ : NiceMV X) :
    IsCompact φ.zeroSet :=
  φ.isClosed_zeroSet.isCompact
end NRR.NiceMV
