-- Prove2me | Theorems.hex_47.hex_78.Thm_PrescribedPointCount_exists_isElliptic_trace_eq_of_not_dvd_pos_pge3
-- name    : PrescribedPointCount.exists_isElliptic_trace_eq_of_not_dvd_pos_pge3
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T00:33:12.925613+00:00
-- url     : https://prove2.me/theorems/4778efb5-bbd6-59a6-a635-c12a06c72782
-- title:
--   Positive ordinary trace: p >= 3
-- statement:
--   Positive ordinary trace branch for primes $p \ge 3$: for $t>0$ with
--   $t^2 \le 4p$ and $p \nmid t$, there is an elliptic curve over $\mathbb{F}_p$
--   with $p + 1 - |E(\mathbb{F}_p)| = t$.
-- source:
--   Deuring existence over F_p for positive ordinary traces; split of PrescribedPointCount.exists_isElliptic_trace_eq_of_not_dvd_pos at p=2.

import Mathlib

namespace PrescribedPointCount

theorem exists_isElliptic_trace_eq_of_not_dvd_pos_pge3 (p : ℕ) [Fact p.Prime] (t : ℤ)
    (ht : t ^ 2 ≤ 4 * (p : ℤ)) (hpt : ¬ (p : ℤ) ∣ t) (hpos : 0 < t) (hp3 : 3 ≤ p) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧
      (p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = t := by
  sorry

end PrescribedPointCount
