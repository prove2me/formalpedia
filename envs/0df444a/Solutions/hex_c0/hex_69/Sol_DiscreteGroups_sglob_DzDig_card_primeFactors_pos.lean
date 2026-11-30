-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.card_primeFactors_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:57.03795+00:00
-- url     : https://prove2.me/submissions/0d52c4a2-cc1f-42c3-bf52-82105d87b058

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
theorem _root_.solution {N : ℕ} (hN : 2 ≤ N) : 1 ≤ #N.primeFactors := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show N ≠ 1 by omega)
  exact card_pos.mpr ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩⟩
end DiscreteGroups.sglob.DzDig
