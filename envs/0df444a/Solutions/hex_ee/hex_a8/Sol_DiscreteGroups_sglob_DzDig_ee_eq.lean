-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.ee_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:56:43.029243+00:00
-- url     : https://prove2.me/submissions/5bc8bc62-3860-4026-8f74-c107096855e0

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
import Theorems.hex_49.hex_f9.Thm_DiscreteGroups_sglob_DzDig_N_eq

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
theorem _root_.solution {p n : ℕ} (hp : 2 ≤ p) : (p ^ n - 1) / (p - 1) = ee p n := by
  rw [N_eq hp, Nat.mul_div_cancel_left _ (by omega : 0 < p - 1)]
end DiscreteGroups.sglob.DzDig
