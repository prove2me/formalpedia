-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.two_pow_card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:53:05.682232+00:00
-- url     : https://prove2.me/submissions/9d83a57b-f063-4394-ae60-f548061f79ad

import Mathlib
import Definitions.hex_6c.hex_99.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigTot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset
namespace DiscreteGroups.sglob.DzDig
theorem _root_.solution {N : ℕ} (hN : 0 < N) : 2 ^ #N.primeFactors ≤ N :=
  (pow_card_le_prod N.primeFactors (fun q => q) 2
      (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)).trans
    (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
end DiscreteGroups.sglob.DzDig
