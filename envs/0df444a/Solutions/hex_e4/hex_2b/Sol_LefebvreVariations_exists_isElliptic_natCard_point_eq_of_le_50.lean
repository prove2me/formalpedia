-- Prove2me | solution 1 for LefebvreVariations.exists_isElliptic_natCard_point_eq_of_le_50
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:55:12.79032+00:00
-- url     : https://prove2.me/submissions/bded2685-9ed9-475c-a7a7-dc8fdf612ef4

import Mathlib
import Theorems.hex_2d.hex_93.Thm_LefebvreVariations_exists_isElliptic_natCard_point_eq_of_le_100

set_option autoImplicit false

namespace LefebvreVariations

/-- **The Deuring–Waterhouse point-count theorem over `𝔽_p` for `p ≤ 50`**: for every prime
`p ≤ 50` and every `N` strictly inside the Hasse window `|N - (p + 1)| < 2√p`, some elliptic curve
over `ZMod p` has exactly `N` points (the point at infinity included). This is the case `p ≤ 50` of
Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*, Abh. Math. Sem. Hamburg
14 (1941) 197–272, in the form of Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS
(4) 2 (1969) 521–560, Theorem 4.1 (cited from memory; Hasse's bound is the converse). -/
theorem exists_isElliptic_natCard_point_eq_of_le_50 (p : ℕ) [Fact p.Prime] (hp : p ≤ 50)
    (N : ℕ) (hN : |(N : ℝ) - ((p : ℝ) + 1)| < 2 * Real.sqrt (p : ℝ)) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧ Nat.card E.toAffine.Point = N :=
  exists_isElliptic_natCard_point_eq_of_le_100 p (le_trans hp (by norm_num)) N hN

end LefebvreVariations

theorem solution (p : ℕ) [Fact p.Prime] (hp : p ≤ 50)
    (N : ℕ) (hN : |(N : ℝ) - ((p : ℝ) + 1)| < 2 * Real.sqrt (p : ℝ)) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧ Nat.card E.toAffine.Point = N :=
  LefebvreVariations.exists_isElliptic_natCard_point_eq_of_le_50 p hp N hN
