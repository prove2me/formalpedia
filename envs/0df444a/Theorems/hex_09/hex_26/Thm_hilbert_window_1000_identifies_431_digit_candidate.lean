-- Prove2me | Theorems.hex_09.hex_26.Thm_hilbert_window_1000_identifies_431_digit_candidate
-- name    : hilbert_window_1000_identifies_431_digit_candidate
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T13:34:51.691194+00:00
-- url     : https://prove2.me/theorems/092683c4-33bf-5112-a04a-45022b13fc48
-- title:
--   Exact Hilbert diagonal identity for the 431-digit prime candidate
-- statement:
--   For the order-500 inverse Hilbert diagonal lcm D and C = binomial(2000,1000), the displayed 431-digit integer equals 714 times C/gcd(C,D), plus one. The primality is certified separately.
-- source:
--   Application of the Hilbert prime window https://prove2.me/theorems/13cba633-d5b9-5ddb-8964-5b8852e2c62e.

import Mathlib
import Theorems.hex_13.hex_cb.Thm_inverse_hilbert_diagonal_binomial_prime_window

theorem hilbert_window_1000_identifies_431_digit_candidate :
    let P : ℕ := 10546702484945627473061682252260864630562212910678123301726296908525970763942397990178997820361620719234567349566796510457781350498140447510436201492991404703933288126595878408782305430056433582393382754841531319679254419203523621665545445889582222594262107736229667825858361014926013512123423555286265785739726169964608644347258495654554451503282568084930472022980296521836422056001916834730324712550221729767302949745992374984819
    let a : ℕ := 1000
    let b := (a+1)/2
    let D := (Finset.range b).lcm (fun i =>
      (i+i+1)*(b+i).choose (b-1-i)*(b+i).choose (b-1-i)*((i+i).choose i)^2)
    let C := (a+a).choose a
    P = 714*(C/C.gcd D)+1 := by sorry
