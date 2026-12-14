-- Prove2me | Theorems.hex_1d.hex_16.Thm_BoundedPrimeGap_zhangTheorem2_TypeI_II
-- name    : BoundedPrimeGap.zhangTheorem2_TypeI_II
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T13:42:12.071956+00:00
-- url     : https://prove2.me/theorems/1d161128-ba8f-5ed8-93ff-59cd457511c6
-- title:
--   Zhang Theorem 2 (§7–§12): Type I/II estimates via dispersion and Weil
-- statement:
--   Zhang (2014), §7--§12: for $\gamma=\alpha*\beta$ of Type I ($x_1<N\le x_2$) or Type II ($x_2<N<2x^{1/2}$), dispersion with the $d=rq$ factorisation, reduction to incomplete Kloosterman sums, Weil's bound (Lemma 11) and the large sieve (Lemma 10) give $\sum_{d,c}|\Delta(\gamma;d,c)|\ll xL^{-A}$. Stated uniformly for a finite list of Type I/II convolutions. Matches §7--§12, Lemmas 10 and 11.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_db.hex_7b.Def_ZhangTheorem2Interface
open Filter
open Topology

namespace BoundedPrimeGap

theorem zhangTheorem2_TypeI_II {h : Fin 3500000 → ℕ} (hh : IsAdmissible h)
    (A : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      ∀ γs : List (ℕ → ℝ),
        (∀ γ ∈ γs, IsTypeI_II_Scale x γ) →
        (γs.map (fun γ => zhangDeltaSum x h γ)).sum ≤
          (x : ℝ) / 3 / (Real.log x) ^ A := by
  sorry
