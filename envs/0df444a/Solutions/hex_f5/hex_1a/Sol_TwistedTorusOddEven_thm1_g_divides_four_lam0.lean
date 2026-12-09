-- Prove2me | solution 1 for TwistedTorusOddEven.thm1_g_divides_four_lam0
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:13:50.694395+00:00
-- url     : https://prove2.me/submissions/edd88acf-b235-40ae-a984-2d84a68d12cb

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN
import Theorems.hex_db.hex_71.Thm_TwistedTorusOddEven_thm1_lam0_mod_q_identity

open TwistedTorusOddEven

theorem solution (p r g : Int)
    (hq : g ∣ (2 * p + 1)) (hm : g ∣ (2 * r - 2)) :
    g ∣ (4 * lam0 p r) := by
  rcases hq with ⟨kq, hkq⟩
  rcases hm with ⟨km, hkm⟩
  refine ⟨kq * (2 * r * (2 * p + 1 + 2 * r) - 2) - km, ?_⟩
  have hid := thm1_lam0_mod_q_identity p r
  have h1 : 4 * lam0 p r = (2 * p + 1) * (2 * r * (2 * p + 1 + 2 * r) - 2) - (2 * r - 2) := by
    omega
  rw [h1, hkq, hkm, Int.mul_assoc g kq, ← Int.mul_sub]
