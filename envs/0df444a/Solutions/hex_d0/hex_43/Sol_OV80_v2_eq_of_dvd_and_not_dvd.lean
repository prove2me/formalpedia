-- Prove2me | solution 1 for OV80.v2_eq_of_dvd_and_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:19:24.98019+00:00
-- url     : https://prove2.me/submissions/dd3c3b57-6935-4cd1-9ea9-b12638647354

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_5c.hex_8d.Thm_OV80_not_pow_v2_succ_dvd
import Theorems.hex_ed.hex_14.Thm_OV80_pow_v2_dvd

open OV80

theorem solution (n k : Nat) (hn : n > 0)
    (hdvd : 2 ^ k ∣ n) (hndvd : ¬ (2 ^ (k + 1) ∣ n)) : v2 n = k := by
  have hv_dvd : 2 ^ v2 n ∣ n := pow_v2_dvd n hn
  have hv_ndvd : ¬ (2 ^ (v2 n + 1) ∣ n) := not_pow_v2_succ_dvd n hn
  if hlt : v2 n < k then
    exfalso
    have hpow : 2 ^ (v2 n + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hlt
    exact hv_ndvd (Nat.dvd_trans hpow hdvd)
  else if hgt : k < v2 n then
    exfalso
    have hpow : 2 ^ (k + 1) ∣ 2 ^ v2 n := Nat.pow_dvd_pow 2 hgt
    exact hndvd (Nat.dvd_trans hpow hv_dvd)
  else
    omega
