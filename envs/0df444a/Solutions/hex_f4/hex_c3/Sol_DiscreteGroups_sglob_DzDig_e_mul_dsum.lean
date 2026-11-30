-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.e_mul_dsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:20:36.797376+00:00
-- url     : https://prove2.me/submissions/f7c42da3-e522-45b0-87e0-a4ca5fd71990

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
import Theorems.hex_49.hex_f9.Thm_DiscreteGroups_sglob_DzDig_N_eq
import Theorems.hex_6a.hex_5f.Thm_DiscreteGroups_sglob_Stick_dsum_frac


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
theorem _root_.solution {p n a : ℕ} (hp : 2 ≤ p) (ha : a < p ^ n - 1) :
    ee p n * Stick.dsum p a = ∑ i ∈ range n, p ^ i * a % (p ^ n - 1) := by
  have h := Stick.dsum_frac hp ha
  have hpos : 0 < p - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [h, N_eq hp]
  ring
end DiscreteGroups.sglob.DzDig
