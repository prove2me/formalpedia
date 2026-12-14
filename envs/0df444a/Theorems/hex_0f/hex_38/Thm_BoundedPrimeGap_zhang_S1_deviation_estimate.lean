-- Prove2me | Theorems.hex_0f.hex_38.Thm_BoundedPrimeGap_zhang_S1_deviation_estimate
-- name    : BoundedPrimeGap.zhang_S1_deviation_estimate
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T07:23:46.623134+00:00
-- url     : https://prove2.me/theorems/0f3879a7-e1c9-5ac8-b660-ff7bb3c83eb1
-- title:
--   S1 main-term deviation bound (k1 < exp(-1200))
-- statement:
--   Analytic leaf for the first sieve moment. There exist sieve data $R,\lambda$ and constants $C>0$, $0\le\kappa_1<e^{-1200}$, $0\le\kappa_2\le\kappa_1\cdot\mathrm{ratio}$ such that, for all large $x$, $|\log(3x)\,S_1-\tfrac{1168}{293}M|\le\kappa_1\cdot\tfrac{1168}{293}M$ with $M=C\,x\,(\log x)^{k_0+2l_0+1}$, $k_0=3.5\times10^6$, $l_0=180$. Here $S_1=\sum_{x<n\le2x}\lambda(n)^2$. The proof is the GPY sieve half: §3 Lemmas 1-3 (Perron formula, $\zeta$ zero-free region) and the $T_1$ computation. No proved platform node supplies it, so it stays Open.
--
--   Matches Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), eqs. (4.19)-(4.21).
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
open Filter

namespace BoundedPrimeGap

theorem zhang_S1_deviation_estimate {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
    ∃ C : ℝ, 0 < C ∧
    ∃ κ1 : ℝ, 0 ≤ κ1 ∧ κ1 < Real.exp (-1200) ∧
    ∃ κ2 : ℝ, 0 ≤ κ2 ∧
      κ2 ≤ κ1 * ((3500000 : ℝ) * 3500361 * (293 / 292) / (361 * 362)) ∧
    ∀ᶠ x : ℕ in atTop,
      |Real.log (3 * (x : ℝ)) * (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n) ^ 2) -
          ((1168 : ℝ) / 293) * zhangMainTerm x C|
        ≤ κ1 * (((1168 : ℝ) / 293) * zhangMainTerm x C) := by
  sorry

end BoundedPrimeGap
