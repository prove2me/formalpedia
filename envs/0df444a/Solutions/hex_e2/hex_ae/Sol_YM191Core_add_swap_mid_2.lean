-- Prove2me | solution 2 for YM191Core.add_swap_mid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:34:37.958158+00:00
-- url     : https://prove2.me/submissions/defdccbb-0eea-4896-9790-dacf739c5d2c

import Theorems.hex_57.hex_af.Thm_YM191Core_add_assoc_c
import Theorems.hex_6a.hex_80.Thm_YM191Core_add_comm_c

open YM191Core

theorem solution (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc_c a b (c + d), ← add_assoc_c b c d, add_comm_c b c, add_assoc_c c b d, ← add_assoc_c]
