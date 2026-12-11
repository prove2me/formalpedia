-- Prove2me | solution 2 for QuantumSchrijver.thm_n5_paley_strictly_below_five_thirds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:47:18.962227+00:00
-- url     : https://prove2.me/submissions/0144bce2-5231-450a-81b7-6682d0e85d5d

import Mathlib
theorem solution :
    let pf : Int := 1 * 1 - 1 * 1 + (-1) * 1
    pf = -1 ∧
    (256 : Int) + 160 + 5 = 421 ∧
    (421 : Int) * 3 < 5 * 256 := by
  intro pf
  refine ⟨by simp [pf], by norm_num, by norm_num⟩
