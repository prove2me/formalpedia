-- Prove2me | solution 1 for NRR.SignedInterval.coe_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:50:02.536521+00:00
-- url     : https://prove2.me/submissions/567c553d-d111-464f-98ee-ca573dc84e9a

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval

set_option autoImplicit true
open NRR
open NRR.SignedInterval
namespace NRR.SignedInterval
theorem _root_.solution : ((left : SignedInterval) : ℝ) = -1 := rfl
end NRR.SignedInterval
