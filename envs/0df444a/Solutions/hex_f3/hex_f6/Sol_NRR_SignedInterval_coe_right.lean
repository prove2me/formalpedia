-- Prove2me | solution 1 for NRR.SignedInterval.coe_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:51:43.047605+00:00
-- url     : https://prove2.me/submissions/b2637a25-9acd-4de1-a81a-dd41f4fb9303

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval

set_option autoImplicit true
open NRR
open NRR.SignedInterval
namespace NRR.SignedInterval
theorem _root_.solution : ((right : SignedInterval) : ℝ) = 1 := rfl
end NRR.SignedInterval
