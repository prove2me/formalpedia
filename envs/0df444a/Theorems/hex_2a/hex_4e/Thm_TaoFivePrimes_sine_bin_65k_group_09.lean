-- Prove2me | Theorems.hex_2a.hex_4e.Thm_TaoFivePrimes_sine_bin_65k_group_09
-- name    : TaoFivePrimes.sine_bin_65k_group_09
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-27T21:50:37.30462+00:00
-- url     : https://prove2.me/theorems/2a4e8a11-2dc1-41fa-ac7a-e04f64a51a6e
-- title:
--   Sine-square enclosures for 65,000-height bins 108–119
-- statement:
--   For each integer $n$ with $108\le n\le 119$, let $b_n$ be the stored rational-enclosure numerator. If
--
--   $$
--   \frac{65000+1290n}{4302}\le x\le\frac{65000+1290(n+1)}{4298},
--   $$
--
--   then $\sin^2 x\le b_n/10000$. The displayed intervals cover the phase of the smoothed kernel for the corresponding zero-height bin when the smoothing denominator is $2150$.
-- source:
--   Exact interval certificate generated from the proved sine-square interval enclosure; intended for the Tao five-primes Chebyshev-error reduction.

import Definitions.hex_07.hex_d5.Def_TaoFivePrimes_SineBinData65k
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

theorem TaoFivePrimes.sine_bin_65k_group_09 (i : Fin 12) (x : ℝ)
    (hx0 : (65000+1290*((i.val:ℝ)+108))/(2*2151) ≤ x)
    (hx1 : x ≤ (65000+1290*((i.val:ℝ)+108)+1290)/(2*2149)) :
    (Real.sin x)^2 ≤ (TaoFivePrimes.sineBinNumerator65k (i.val+108):ℝ)/10000 := by sorry
