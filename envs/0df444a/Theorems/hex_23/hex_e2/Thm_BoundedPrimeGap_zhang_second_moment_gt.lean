-- Prove2me | Theorems.hex_23.hex_e2.Thm_BoundedPrimeGap_zhang_second_moment_gt
-- name    : BoundedPrimeGap.zhang_second_moment_gt
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T06:41:56.643483+00:00
-- url     : https://prove2.me/theorems/23e27b54-3f3f-502b-860c-e59475be5453
-- title:
--   Zhang's strict second-moment inequality
-- statement:
--   The analytic core of Zhang's theorem (paper Theorem 1, Sections 2-14), in the indicator-weighted GPY form. For every admissible tuple $h: \mathrm{Fin}(3\,500\,000)\to\mathbb N$ and all sufficiently large $x$, there exist a parameter $R$ and weights $\lambda$ such that the Selberg weight $\lambda(n)$ (here `zhangW`) has a strictly larger second moment when weighted by the number of prime translates $n+h_i$ than when weighted by the indicator alone. This strict inequality is what forces two distinct primes into one translate. Its proof is the deep part of the paper: GPY sieve main terms plus prime distribution in smooth moduli at level $1/2+1/584$.
-- source:
--   Yitang Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), 1121-1174. https://doi.org/10.4007/annals.2014.179.3.7, Sections 2-14

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
open Filter BoundedPrimeGap

namespace BoundedPrimeGap

theorem zhang_second_moment_gt {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∀ᶠ x : ℕ in atTop,
      ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
        (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n)^2)
        <
        (∑ n ∈ Finset.Ioc x (2 * x),
          (∑ i : Fin 3500000, (if (n + h i).Prime then (1 : ℝ) else 0)) *
            (zhangW h R lam n)^2) := by
  sorry

end BoundedPrimeGap
