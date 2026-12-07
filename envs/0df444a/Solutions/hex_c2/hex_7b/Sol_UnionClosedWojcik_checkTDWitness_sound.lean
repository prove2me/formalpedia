-- Prove2me | solution 1 for UnionClosedWojcik.checkTDWitness_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:12:29.983303+00:00
-- url     : https://prove2.me/submissions/3a95ddc6-300a-48bf-b43f-2204df29f700

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik
import Theorems.hex_3c.hex_7a.Thm_UnionClosedWojcik_reimer_lower_from_root_witness

open UnionClosedWojcik in
theorem solution (t d k p q S0 S1 : Nat)
    (hcap : 0 < k → d * 2 ^ (k - 1) < 2 ^ t - d → (d - 1) * (1 + k) ≤ S1)
    (hreimer : (2 ^ t - d) ^ (2 ^ t - d) ≤ 2 ^ (2 * S0))
    (hcert : checkTDWitness t d k p q = true) :
    t * 2 ^ (t - 1) - (t + 1) / 2 ≤ S1 + S0 := by
  unfold checkTDWitness at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨hm0, hp⟩, hk1⟩, hklt⟩, hqR⟩, hroot⟩
  have hS1 : (d - 1) * (1 + k) ≤ S1 := hcap (by omega) hklt
  have hS0 : t * 2 ^ (t - 1) - (t + 1) / 2 - (d - 1) * (1 + k) ≤ S0 :=
    reimer_lower_from_root_witness (2 ^ t - d) S0 _ p q hm0 hp hqR hroot hreimer
  omega
