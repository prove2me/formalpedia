-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.pow_mul_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:53:28.041968+00:00
-- url     : https://prove2.me/submissions/fd125e85-d5ac-4d1d-91e7-afa2a4a95dc2

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Theorems.hex_ca.hex_4a.Thm_DiscreteGroups_sglob_Stick_mul_mod_pred_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) {f a i : ℕ} (ha : a < p ^ f - 1) (hi : i ≤ f) :
    p ^ i * a % (p ^ f - 1) + (p ^ f - 1) * (a / p ^ (f - i)) = p ^ i * a := by
  have h : p ^ f = p ^ i * p ^ (f - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [h] at ha ⊢
  exact mul_mod_pred_add ha
end DiscreteGroups.sglob.Stick
