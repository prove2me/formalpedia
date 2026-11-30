-- Prove2me | Theorems.hex_2d.hex_dc.Thm_CyclicForrelation_Even_biased_lower_bound
-- name    : CyclicForrelation.Even.biased_lower_bound
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-11-27T16:42:36.537797+00:00
-- url     : https://prove2.me/theorems/2ddc1eb1-9334-4585-9d53-ecbede1425e1
-- title:
--   Theorem 4 proof, Eq. (18) — $576\varepsilon^2(T/m)^m\ge N^{m-1}$ for $\sqrt{3/N}\le\varepsilon\le1/8$
-- statement:
--   Let $n\in\mathbb N$, $N=2^n$, $m\ge2$, and let $\varepsilon$ satisfy
--   $$\sqrt{3/N}\ \le\ \varepsilon\ \le\ \tfrac18 .$$
--   Suppose a randomized nonadaptive algorithm makes at most $T$ oracle queries at every outcome of its private randomness and estimates $T_{2m}(f)$ to additive error $\varepsilon$ with probability at least $2/3$ on every tuple of sign functions $f$. Then
--   $$N^{m-1}\ \le\ 576\,\varepsilon^2\Big(\frac Tm\Big)^m,$$
--   equivalently $T\ge m\,(N^{m-1}/(576\varepsilon^2))^{1/m}$, which is the first inequality of Eq. (18).
--
--   This is the accuracy-dependent part of the proof of Theorem 4. The last oracle of Construction 2 is replaced by $B(y)\prod_j A_j(y+t_j)$ with $B(y)$ independent signs of mean $4\varepsilon\sigma$, so that $T_{2m}=N^{-1}\sum_yB(y)$ (Eq. (12)). Chebyshev shows an $\varepsilon$-estimator recovers $\sigma$ with probability $\ge7/12$, forcing $\mathrm{TV}(P_+,P_-)\ge1/6$, while the collision count gives $\mathrm{TV}(P_+,P_-)\le4\varepsilon\sqrt{(T/m)^m/N^{m-1}}$ (Eqs. (16)–(17)).
--
--   **Formalization Note** The range $\sqrt{3/N}\le\varepsilon$ is encoded as $3\le N\varepsilon^2$ (with $\varepsilon>0$), and the conclusion is the polynomial form before taking $m$-th roots.
-- source:
--   Zhang–Shao, Exponential Quantum–Classical Query Separations for Cyclic Forrelation (STOC 2027 submission 333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf; arXiv:2610.41694), Section 2.1, proof of Theorem 4, pp. 11–13: Eqs. (15)–(18) on pp. 12–13, range √(3/N) ≤ ε ≤ 1/8 (footnote 6).

import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity

namespace CyclicForrelation.Even

/-- Eqs. (17)–(18), before taking m-th roots: for √(3/N) ≤ ε ≤ 1/8 (stated as 3 ≤ N ε²),
any nonadaptive algorithm of cost q estimating T_{2m} to accuracy ε with success 2/3
satisfies N^(m-1) ≤ 576 ε² (q/m)^m. -/
theorem biased_lower_bound (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hεN : 3 ≤ (cubeSize n : ℝ) * ε ^ 2) (q : ℕ) (hq : Achievable n (2 * m) ε (2 / 3) q) :
    (cubeSize n : ℝ) ^ (m - 1) ≤ 576 * ε ^ 2 * ((q : ℝ) / m) ^ m := by sorry

end CyclicForrelation.Even
