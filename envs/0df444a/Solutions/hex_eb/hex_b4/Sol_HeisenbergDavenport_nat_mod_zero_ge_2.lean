-- Prove2me | solution 2 for HeisenbergDavenport.nat_mod_zero_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:10:12.640157+00:00
-- url     : https://prove2.me/submissions/e1037028-1e1f-4102-839d-8a790348a822

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (a p : Nat) (hpos : 1 ≤ a) (hmod : a % p = 0) : p ≤ a := by
  rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · omega
  · have hm : p * 1 ≤ p * q := Nat.mul_le_mul_left p hq_pos
    omega
