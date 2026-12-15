-- Prove2me | solution 1 for Helfgott.a1_piece_3_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:25:09.458653+00:00
-- url     : https://prove2.me/submissions/9ed6d8cf-eb96-49bc-988a-3241c571a929

import Mathlib
import Theorems.hex_ea.hex_03.Thm_Helfgott_V12Endpoint_main_endpoint
import Theorems.hex_fc.hex_6c.Thm_Helfgott_V12Endpoint_sec_endpoint
import Theorems.hex_8d.hex_e9.Thm_Helfgott_V12Endpoint_endpoint_finish

open TernaryGoldbach.MinorArcs
open Real
set_option maxHeartbeats 4000000

theorem solution {L : ℝ} (haL : (18.3 : ℝ) ≤ L) (hLb : L ≤ 19.5) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  by_cases h0 : L ≤ 18.6
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 18.3) (sa := 4.27784) (m := 70.40467) (s := 37.71437)
        (by norm_num) haL (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 18.3) (b := 18.6) (u₁ := (2 + 0.8219)) (u₂ := (2 + 0.5328))
          (m := 70.40467) (by norm_num) haL h0
          (log_le_num 2 0.8219 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.5328 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 18.3) (b := 18.6) (u₃ := (3 + 0.6164))
          (rA := 4.42504) (rB := 5.48539) (rC := 4.18347) (rI := 4.14745)
          (rD := 6.09919) (w := 0.94536) (s := 37.71437) (by norm_num) haL h0
          (log_le_num 3 0.6164 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h1 : L ≤ 18.9
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 18.6) (sa := 4.31277) (m := 72.62518) (s := 37.98164)
        (by norm_num) (le_of_lt (lt_of_not_ge h0)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 18.6) (b := 18.9) (u₁ := (2 + 0.8396)) (u₂ := (2 + 0.5564))
          (m := 72.62518) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 2 0.8396 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.5564 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 18.6) (b := 18.9) (u₃ := (3 + 0.6324))
          (rA := 4.45881) (rB := 5.53981) (rC := 4.21918) (rI := 4.18346)
          (rD := 6.14818) (w := 0.94718) (s := 37.98164) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 3 0.6324 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h2 : L ≤ 19.2
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 18.9) (sa := 4.34741) (m := 74.85524) (s := 38.24746)
        (by norm_num) (le_of_lt (lt_of_not_ge h1)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 18.9) (b := 19.2) (u₁ := (2 + 0.8570)) (u₂ := (2 + 0.5794))
          (m := 74.85524) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 2 0.8570 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.5794 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 18.9) (b := 19.2) (u₃ := (3 + 0.6481))
          (rA := 4.49232) (rB := 5.59370) (rC := 4.25458) (rI := 4.21917)
          (rD := 6.19678) (w := 0.94896) (s := 38.24746) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 3 0.6481 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 19.2) (sa := 4.38178) (m := 77.09568) (s := 38.51202)
        (by norm_num) (le_of_lt (lt_of_not_ge h2)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 19.2) (b := 19.5) (u₁ := (2 + 0.8741)) (u₂ := (2 + 0.6019))
          (m := 77.09568) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 2 0.8741 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.6019 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 19.2) (b := 19.5) (u₃ := (3 + 0.6636))
          (rA := 4.52559) (rB := 5.64708) (rC := 4.28969) (rI := 4.25457)
          (rD := 6.24500) (w := 0.95072) (s := 38.51202) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 3 0.6636 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))

#print axioms solution
