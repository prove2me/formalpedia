-- Prove2me | solution 1 for AsymptoticMMSCore.approx_mms_bonus_and_relax
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:47:16.877668+00:00
-- url     : https://prove2.me/submissions/1940aad7-d28c-4887-b5cd-0ee228a76ea8

import Definitions.hex_ed.hex_80.Def_AsymptoticMMSCore_94RA75

open AsymptoticMMSCore

theorem solution (D E E' mu u b : Int)
    (hD : 0 ≤ D) (hmu : 0 ≤ mu) (hb : 0 ≤ b) (hEE : E ≤ E')
    (hmms : (D - E) * mu ≤ D * u) :
    (D - E) * mu ≤ D * (u + b) ∧ (D - E') * mu ≤ D * u := by
  constructor
  · have h1 : 0 ≤ D * b := Int.mul_nonneg hD hb
    rw [Int.mul_add]; omega
  · have h2 : (D - E') * mu ≤ (D - E) * mu := Int.mul_le_mul_of_nonneg_right (by omega) hmu
    omega
