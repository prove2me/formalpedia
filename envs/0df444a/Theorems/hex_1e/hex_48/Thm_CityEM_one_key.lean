-- Prove2me | Theorems.hex_1e.hex_48.Thm_CityEM_one_key
-- name    : CityEM.one_key
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:16:43.234989+00:00
-- url     : https://prove2.me/theorems/1e48e7f5-00c0-58e8-ae66-0873cc384b10
-- title:
--   Single-key Even–Mansour is a strong PRP
-- statement:
--   Let $X$ be a finite abelian group with $N=|X|$. With a single uniform key $k\in X$ used on both sides, $E(x) = P(x+k)+k$ for a uniform public permutation $P$, every deterministic adaptive distinguisher with two-sided access to the construction ($\le q_e$ queries) and to $P$ ($\le q_p$ queries) has advantage at most $2\,q_e\,q_p/N$ in distinguishing $(E,P)$ from $(\pi,P)$ with $\pi$ an independent uniform permutation.
-- source:
--   Dunkelman–Keller–Shamir, Minimalism in Cryptography, EUROCRYPT 2012, https://doi.org/10.1007/978-3-642-29011-4_21, Section 3

import Definitions.hex_f6.hex_84.Def_CityEM

namespace CityEM

/-- Single-key Even–Mansour (`k₁ = k₂`) has the same bound: advantage at most
`2·qe·qp / |X|`. -/
theorem one_key {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    (D : LubyRackoff.Dist (Query X) X) (qe qp : ℕ) (hD : QueryBounded D qe qp) :
    emAdv1 D ≤ 2 * qe * qp / Fintype.card X := by
  sorry

end CityEM
