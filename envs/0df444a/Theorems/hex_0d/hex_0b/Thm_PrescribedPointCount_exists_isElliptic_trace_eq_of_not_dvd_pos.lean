-- Prove2me | Theorems.hex_0d.hex_0b.Thm_PrescribedPointCount_exists_isElliptic_trace_eq_of_not_dvd_pos
-- name    : PrescribedPointCount.exists_isElliptic_trace_eq_of_not_dvd_pos
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T00:28:36.437638+00:00
-- url     : https://prove2.me/theorems/0d0b3411-063e-5af1-baff-aee5c36d51e3
-- title:
--   Ordinary trace existence: t > 0 branch
-- statement:
--   Deuring's theorem for positive ordinary trace $t > 0$: for prime $p$ and
--   integer $t$ with $t^2 \le 4p$ and $p \nmid t$, there is an elliptic curve
--   $E/\mathbb{F}_p$ with $p + 1 - |E(\mathbb{F}_p)| = t$.
-- source:
--   Deuring existence over F_p for ordinary traces, Deuring 1941; sign split of PrescribedPointCount.exists_isElliptic_trace_eq_of_not_dvd.

import Mathlib

namespace PrescribedPointCount

theorem exists_isElliptic_trace_eq_of_not_dvd_pos (p : ℕ) [Fact p.Prime] (t : ℤ)
    (ht : t ^ 2 ≤ 4 * (p : ℤ)) (hpt : ¬ (p : ℤ) ∣ t) (hpos : 0 < t) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧
      (p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = t := by
  sorry

end PrescribedPointCount
