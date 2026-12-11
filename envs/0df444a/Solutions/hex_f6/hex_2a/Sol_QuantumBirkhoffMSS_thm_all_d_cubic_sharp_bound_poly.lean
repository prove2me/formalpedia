-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_all_d_cubic_sharp_bound_poly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:42:25.808815+00:00
-- url     : https://prove2.me/submissions/7e672856-82fe-45ce-b50b-4f17fae42e42

import Mathlib
import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ
open QuantumBirkhoffMSS
theorem solution (d s : Int) (hd : 3 ≤ d) (hs : 1 ≤ s) :
    0 ≤ s * s * s + (d - 2) * (s * s) - (d - 1) * s := by
  have h : 0 ≤ s * s + (d - 2) * s - (d - 1) := by nlinarith
  nlinarith [mul_nonneg (by omega : (0:Int) ≤ s) h]
