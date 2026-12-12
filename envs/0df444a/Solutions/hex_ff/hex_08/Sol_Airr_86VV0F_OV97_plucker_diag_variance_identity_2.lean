-- Prove2me | solution 2 for Airr_86VV0F.OV97.plucker_diag_variance_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:43:19.953409+00:00
-- url     : https://prove2.me/submissions/87e35bf7-7acc-4af5-a4f6-f9d0050af713

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (a b c d e f : Int) :
    (a + c + e) * (b + d + f) +
    (a + d + f) * (b + c + e) +
    (b + c + f) * (a + d + e) +
    (b + d + e) * (a + c + f) =
    4 * (a * b + c * d + e * f) +
    2 * ((a + b) * (c + d) + (a + b) * (e + f) + (c + d) * (e + f)) := by
  have h1 : (a + c + e) * (b + d + f) =
      a * b + a * d + a * f + c * b + c * d + c * f + e * b + e * d + e * f := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have h2 : (a + d + f) * (b + c + e) =
      a * b + a * c + a * e + d * b + d * c + d * e + f * b + f * c + f * e := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have h3 : (b + c + f) * (a + d + e) =
      b * a + b * d + b * e + c * a + c * d + c * e + f * a + f * d + f * e := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have h4 : (b + d + e) * (a + c + f) =
      b * a + b * c + b * f + d * a + d * c + d * f + e * a + e * c + e * f := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have hr : 4 * (a * b + c * d + e * f) +
      2 * ((a + b) * (c + d) + (a + b) * (e + f) + (c + d) * (e + f)) =
      4 * (a * b) + 4 * (c * d) + 4 * (e * f) +
      2 * (a * c) + 2 * (a * d) + 2 * (b * c) + 2 * (b * d) +
      2 * (a * e) + 2 * (a * f) + 2 * (b * e) + 2 * (b * f) +
      2 * (c * e) + 2 * (c * f) + 2 * (d * e) + 2 * (d * f) := by
    simp only [Int.add_mul, Int.mul_add]; omega
  rw [h1, h2, h3, h4, hr]
  have hc1 : c * b = b * c := Int.mul_comm c b
  have hc2 : e * b = b * e := Int.mul_comm e b
  have hc3 : e * d = d * e := Int.mul_comm e d
  have hc4 : d * b = b * d := Int.mul_comm d b
  have hc5 : d * c = c * d := Int.mul_comm d c
  have hc6 : f * b = b * f := Int.mul_comm f b
  have hc7 : f * c = c * f := Int.mul_comm f c
  have hc8 : f * e = e * f := Int.mul_comm f e
  have hc9 : b * a = a * b := Int.mul_comm b a
  have hc10 : c * a = a * c := Int.mul_comm c a
  have hc11 : f * a = a * f := Int.mul_comm f a
  have hc12 : f * d = d * f := Int.mul_comm f d
  have hc13 : d * a = a * d := Int.mul_comm d a
  have hc14 : e * a = a * e := Int.mul_comm e a
  have hc15 : e * c = c * e := Int.mul_comm e c
  omega
