-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.cnt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:09:02.103121+00:00
-- url     : https://prove2.me/submissions/ddd01b9d-6874-4e1c-8135-fa9fd738f414

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
import Theorems.hex_49.hex_f9.Thm_DiscreteGroups_sglob_DzDig_N_eq
import Theorems.hex_7b.hex_b4.Thm_DiscreteGroups_sglob_DzDig_N_pos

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
theorem _root_.solution {p n y : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) : cnt p n y (p - 1) = 0 := by
  unfold cnt
  have hNpos := N_pos hp hn
  rw [filter_false_of_mem, card_empty]
  intro i _ hle
  have hlt : p ^ i * y % (p ^ n - 1) < ee p n * (p - 1) := by
    rw [mul_comm (ee p n), ← N_eq hp]; exact Nat.mod_lt _ hNpos
  have := Nat.div_lt_of_lt_mul hlt
  omega
end DiscreteGroups.sglob.DzDig
