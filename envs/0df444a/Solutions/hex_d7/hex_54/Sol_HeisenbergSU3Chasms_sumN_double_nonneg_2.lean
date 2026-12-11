-- Prove2me | solution 2 for HeisenbergSU3Chasms.sumN_double_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:02:48.970351+00:00
-- url     : https://prove2.me/submissions/8de7c6b3-fcdb-4860-9b63-2104ef46d259

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_85.hex_19.Thm_HeisenbergSU3Chasms_sumN_nonneg

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f : Nat → Nat → Rat)
    (h : ∀ i j, i < n → j < n → 0 ≤ f i j) :
    0 ≤ sumN n (fun i => sumN n (fun j => f i j)) :=
  sumN_nonneg n _ (fun i hi => sumN_nonneg n _ (fun j hj => h i j hi hj))
