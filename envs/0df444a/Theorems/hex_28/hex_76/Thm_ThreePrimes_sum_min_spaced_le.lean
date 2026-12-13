-- Prove2me | Theorems.hex_28.hex_76.Thm_ThreePrimes_sum_min_spaced_le
-- name    : ThreePrimes.sum_min_spaced_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:35.430026+00:00
-- url     : https://prove2.me/theorems/2876e93f-21f0-53ca-83cf-ef4fea5bb1d9
-- title:
--   Sums of min(Y, 1/‖x‖) over well-spaced points
-- statement:
--   Let $0 < \delta \le 1$, let $(x_r)_{r \in s}$ be points with $\|x_r - x_{r'}\| \ge \delta$ for $r \ne r'$ ($\|\cdot\|$ the distance to the nearest integer), and let $Y \ge 0$ and $g$ satisfy $g(r) \le Y$ and $g(r)\|x_r\| \le 1$ on $s$. Then
--   $$\sum_{r \in s} g(r) \le 2Y + \frac 2\delta\Big(1 + \log\frac 1\delta\Big).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Spacing.lean#L46-L157

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_min_spaced_le {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (s : Finset ι) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (x r - x r')) {Y : ℝ} (hY : 0 ≤ Y)
    (g : ι → ℝ) (hgY : ∀ r ∈ s, g r ≤ Y) (hgd : ∀ r ∈ s, g r * distInt (x r) ≤ 1) :
    ∑ r ∈ s, g r ≤ 2 * Y + 2 / δ * (1 + Real.log (1 / δ)) := by sorry
