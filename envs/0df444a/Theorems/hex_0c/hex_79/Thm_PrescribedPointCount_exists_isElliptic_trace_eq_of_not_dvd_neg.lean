-- Prove2me | Theorems.hex_0c.hex_79.Thm_PrescribedPointCount_exists_isElliptic_trace_eq_of_not_dvd_neg
-- name    : PrescribedPointCount.exists_isElliptic_trace_eq_of_not_dvd_neg
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T00:28:46.191916+00:00
-- url     : https://prove2.me/theorems/0c791986-559a-5139-84b5-ec40713ad793
-- title:
--   Ordinary trace existence: t < 0 branch
-- statement:
--   Deuring's theorem for negative ordinary trace $t < 0$: for prime $p$ and
--   integer $t$ with $t^2 \le 4p$ and $p \nmid t$, there is an elliptic curve
--   $E/\mathbb{F}_p$ with $p + 1 - |E(\mathbb{F}_p)| = t$.
-- source:
--   Deuring existence over F_p for ordinary traces, Deuring 1941; sign split of PrescribedPointCount.exists_isElliptic_trace_eq_of_not_dvd.

import Mathlib

namespace PrescribedPointCount

theorem exists_isElliptic_trace_eq_of_not_dvd_neg (p : ℕ) [Fact p.Prime] (t : ℤ)
    (ht : t ^ 2 ≤ 4 * (p : ℤ)) (hpt : ¬ (p : ℤ) ∣ t) (hneg : t < 0) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧
      (p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = t := by
  sorry

end PrescribedPointCount
