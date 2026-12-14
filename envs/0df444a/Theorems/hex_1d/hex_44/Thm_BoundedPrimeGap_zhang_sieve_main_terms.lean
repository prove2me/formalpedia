-- Prove2me | Theorems.hex_1d.hex_44.Thm_BoundedPrimeGap_zhang_sieve_main_terms
-- name    : BoundedPrimeGap.zhang_sieve_main_terms
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T07:25:16.03919+00:00
-- url     : https://prove2.me/theorems/1d44839d-27ee-50f1-9824-d31035623b47
-- title:
--   Paired sieve main-term estimates
-- statement:
--   Assembly: for all large $x$ there are shared sieve data $(R,\lambda,C,\kappa_1,\kappa_2)$ simultaneously satisfying the S1 upper bound (4.20) and S2 lower bound (5.6). Reduces to the two main-term bound nodes.
--
--   Matches Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), eqs. (4.20), (5.6).
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
open Filter

namespace BoundedPrimeGap

theorem zhang_sieve_main_terms {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∀ᶠ x : ℕ in atTop,
      ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
        ∃ C : ℝ, 0 < C ∧
        ∃ κ1 : ℝ, 0 ≤ κ1 ∧ κ1 < Real.exp (-1200) ∧
        ∃ κ2 : ℝ, 0 ≤ κ2 ∧
          κ2 ≤ κ1 * ((3500000 : ℝ) * 3500361 * (293 / 292) / (361 * 362)) ∧
        -- (4.20), with log(3x) ≈ log x = 4 log D/(1+4ϖ)
        Real.log (3 * (x : ℝ)) *
            (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n) ^ 2)
          ≤ (1168 : ℝ) / 293 * (1 + κ1) *
              C * (x : ℝ) * (Real.log (x : ℝ)) ^ (3500000 + 2 * 180 + 1) ∧
        -- (5.6)
        (722 : ℝ) / 181 * (3500000 : ℝ) / 3500361 * (1 - κ2) *
              C * (x : ℝ) * (Real.log (x : ℝ)) ^ (3500000 + 2 * 180 + 1)
          ≤ (∑ n ∈ Finset.Ioc x (2 * x),
              (∑ i : Fin 3500000,
                if (n + h i).Prime then Real.log (n + h i : ℝ) else 0) *
                (zhangW h R lam n) ^ 2) := by
  sorry

end BoundedPrimeGap
