-- Prove2me | Theorems.hex_45.hex_e8.Thm_ElliottHalberstam_le_of_three_four_one
-- name    : ElliottHalberstam.le_of_three_four_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:56:01.108225+00:00
-- url     : https://prove2.me/theorems/45e8b316-3dfb-5f02-9e53-a14a21f027d6
-- title:
--   The arithmetic behind the 3-4-1 argument
-- statement:
--   Let $P, L, R \ge 0$ with $1 \le P^3L^4R$, and $x > 0$, $T \ge 1$, $a, b \ge 1$, $0 < \kappa \le 1$ with $P \le aT/x$ and $R \le bT/\kappa$. Then with $c = 1/(ab)$,
--   $$\frac{c\,x^{3/4}\kappa}{T} \le L .$$
--
--   _Role:_ extracts a lower bound for $|L(s,\chi)|$ from the inequality $|\zeta^3 L(\chi)^4 L(\chi^2)| \ge 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionLowerBounds.lean#L98-L152

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.le_of_three_four_one {P L R a b T x κ c : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (h : 1 ≤ P ^ 3 * L ^ 4 * R) (hx : 0 < x) (hT : 1 ≤ T) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hPa : P ≤ a * T / x) (hRb : R ≤ b * T / κ)
    (hc : c = 1 / (a * b)) :
    c * x ^ (3 / 4 : ℝ) * κ / T ≤ L := by sorry
