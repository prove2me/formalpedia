-- Prove2me | Theorems.hex_26.hex_f3.Thm_AutobidInapprox_poly_gap_arith
-- name    : AutobidInapprox.poly_gap_arith
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:01:36.420691+00:00
-- url     : https://prove2.me/theorems/26f3fcb6-70d1-54b7-833b-5335c7ff3b9a
-- title:
--   Corollary 3.12 bookkeeping: gap $|E|^c/3\ge\frac13(nk/C^2)^{c/(2(1+ac))}$
-- statement:
--   This is the size bookkeeping that turns the revenue gap of Theorem 3.10 into the polynomial factor of Corollary 3.12, under the projection games conjecture (Conjecture 3.5).
--
--   Let $|E|\ge1$, $C>0$, $c>0$ and $a\ge0$. Take soundness $\delta=|E|^{-c}$, and suppose the alphabet satisfies $|\Sigma|\le(1/\delta)^a=|E|^{ac}$, as allowed by Conjecture 3.5 with $|\Sigma|=\mathrm{poly}(1/\delta)$. Suppose further that the instance has $nk\le(C|E||\Sigma|)^2$, since it has $O(|E||\Sigma|)$ autobidders and items. Then
--   $$\Bigl(\frac{nk}{C^2}\Bigr)^{\frac{c}{2(1+ac)}}\ \le\ |E|^c,\qquad\text{and}\qquad \frac{1}{3\delta}=\frac{|E|^c}{3}.$$
--
--   In the soundness case revenue is at most $3\delta|E|$, while in the completeness case it is at least $|E|$. The revenue gap $1/(3\delta)=|E|^c/3$ is therefore at least a fixed positive power of $nk$ (up to constants). This is the polynomial inapproximability $(nk)^{\Omega(1)}$ of Corollary 3.12.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, paragraph before Corollary 3.12 (p. 16: 'assuming Conjecture 3.5, we can take |Sigma| = poly(1/delta). If delta = 1/|E|^c ... we obtain an Omega(poly(|E|)) gap in the revenue and the instance has size poly(|E|)')

import Mathlib

namespace AutobidInapprox

/-- **Size bookkeeping behind Corollary 3.12** (arXiv:2602.09110v1, p. 16). Under the projection
games conjecture the alphabet obeys `|Σ| ≤ (1/δ)^a = |E|^{ac}` for `δ = |E|^{−c}`. If
`nk ≤ (C|E||Σ|)²`, then the revenue gap `1/(3δ) = |E|^c/3` satisfies
`(nk/C²)^{c/(2(1+ac))} ≤ |E|^c`, i.e. it is polynomial in `nk`. -/
theorem poly_gap_arith (E C s N c a : ℝ) (hE : 1 ≤ E) (hC : 0 < C) (hc : 0 < c) (ha : 0 ≤ a)
    (hs : 0 < s) (hsig : s ≤ E ^ (a * c)) (hN0 : 0 ≤ N) (hN : N ≤ (C * E * s) ^ 2) :
    (N / C ^ 2) ^ (c / (2 * (1 + a * c))) ≤ E ^ c ∧ 1 / (3 * E ^ (-c)) = E ^ c / 3 := by sorry

end AutobidInapprox
