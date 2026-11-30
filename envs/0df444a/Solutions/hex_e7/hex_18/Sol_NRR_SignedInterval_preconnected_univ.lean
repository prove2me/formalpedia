-- Prove2me | solution 1 for NRR.SignedInterval.preconnected_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:33.693474+00:00
-- url     : https://prove2.me/submissions/0fa7f2ba-ada3-4f30-a1d1-efb53ff96348

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval

set_option autoImplicit true
open NRR
open NRR.SignedInterval
namespace NRR.SignedInterval
theorem _root_.solution : IsPreconnected (Set.univ : Set SignedInterval) :=
  isPreconnected_univ
end NRR.SignedInterval
