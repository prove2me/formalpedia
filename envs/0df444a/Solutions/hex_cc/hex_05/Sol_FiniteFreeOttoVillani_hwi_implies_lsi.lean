-- Prove2me | solution 1 for FiniteFreeOttoVillani.hwi_implies_lsi
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:58:38.681391+00:00
-- url     : https://prove2.me/submissions/3eaff4d7-8247-4452-8cef-2967bfd527b6

import Theorems.hex_74.hex_9a.Thm_FiniteFreeOttoVillani_strong_convexity_implies_lsi

open FiniteFreeOttoVillani

theorem solution (kappa dF G W : Int) (hk : 0 ≤ kappa)
    (hhwi : 2 * dF ≤ 2 * (G * W) - kappa * (W * W)) :
    2 * kappa * dF ≤ G * G := by
  have hconv : 2 * dF ≤ 2 * G * W - kappa * (W * W) := by
    rw [Int.mul_assoc 2 G W]
    exact hhwi
  exact strong_convexity_implies_lsi kappa dF G W hk hconv
