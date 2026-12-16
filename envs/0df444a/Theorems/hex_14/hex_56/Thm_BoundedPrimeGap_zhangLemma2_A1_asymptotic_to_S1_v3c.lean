-- Prove2me | Theorems.hex_14.hex_56.Thm_BoundedPrimeGap_zhangLemma2_A1_asymptotic_to_S1_v3c
-- name    : BoundedPrimeGap.zhangLemma2_A1_asymptotic_to_S1_v3c
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-16T13:53:01.21322+00:00
-- url     : https://prove2.me/theorems/1456a5e3-7917-575e-b69d-bb6bb019bc0d
-- title:
--   Zhang section 4 v3c: from the A1(d) asymptotic to the S1 main term
-- statement:
--   Zhang (2014), section 4, equations (4.1)-(4.21).  Given the Lemma 2 asymptotic (hO4), expanding the GPY sieve square S1 and inserting the asymptotic for A1(d) yields log(3x) S1 = (1168/293) M + O(kappa1 M) with kappa1 < exp(-1200), M = C x (log x)^(k0+2l0+1).  This matches exactly the existing zhang_S1_deviation_estimate goal.  The section-4 binomial/dispersion rearrangement remains an Open leaf.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
import Definitions.hex_be.hex_48.Def_ZhangLemma2Contour_v3
open Filter
open Topology
open Complex

namespace BoundedPrimeGap

theorem zhangLemma2_A1_asymptotic_to_S1_v3c
    (hO4 : ∀ {k : ℕ} (h : Fin k → ℕ),
      ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℕ in atTop, ∀ d : ℕ, d ≠ 0 → (d : ℝ) < zhangD x →
        ‖zhangA1Sum h x d -
          (zhangTheta1Local h d 0 / (Nat.factorial zhangL0 : ℂ)) *
            (Real.log (zhangD x / (d : ℝ)) : ℂ) ^ zhangL0‖
        ≤ C * (Real.log (x : ℝ)) ^ zhangL0)
    {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
    ∃ C : ℝ, 0 < C ∧
    ∃ κ1 : ℝ, 0 ≤ κ1 ∧ κ1 < Real.exp (-1200) ∧
    ∃ κ2 : ℝ, 0 ≤ κ2 ∧
      κ2 ≤ κ1 * ((3500000 : ℝ) * 3500361 * (293 / 292) / (361 * 362)) ∧
    ∀ᶠ x : ℕ in atTop,
      |Real.log (3 * (x : ℝ)) *
          (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n) ^ 2) -
        ((1168 : ℝ) / 293) * zhangMainTerm x C|
        ≤ κ1 * (((1168 : ℝ) / 293) * zhangMainTerm x C) := by
  sorry

end BoundedPrimeGap
