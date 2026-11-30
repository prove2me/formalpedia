-- Prove2me | solution 1 for NRR.SignedInterval.coord_center
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:49:54.91705+00:00
-- url     : https://prove2.me/submissions/525ca9a0-a720-4927-adcb-5a2fc1a8c991

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval

set_option autoImplicit true
open NRR
open NRR.SignedInterval
namespace NRR.SignedInterval
theorem _root_.solution : coord center = 0 := rfl
end NRR.SignedInterval
