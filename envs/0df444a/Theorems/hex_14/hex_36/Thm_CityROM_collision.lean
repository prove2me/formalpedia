-- Prove2me | Theorems.hex_14.hex_36.Thm_CityROM_collision
-- name    : CityROM.collision
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:53.157284+00:00
-- url     : https://prove2.me/theorems/14367003-a891-5190-83dc-7228ce1e9873
-- title:
--   Birthday bound: collision resistance of a random oracle
-- statement:
--   Let $H:D\to R$ be a uniformly random function on finite sets. Let $\mathcal A$ be an oracle adversary with finite coins that makes at most $q$ queries to $H$ and outputs a pair $(x,x')\in D^2$. Then
--   $$\Pr\bigl[x\neq x'\ \wedge\ H(x)=H(x')\bigr]\le\frac{(q+2)(q+1)}{2\,|R|}.$$
--   The two output points are not counted among the $q$ queries; the bound accounts for them. This is the baseline collision bound for any hash function modelled as a random oracle.
--
--   **Formalization Note** Probabilities are normalized counts over finite types (`prob`, $0$ on an empty type); the random oracle is a uniform element of the finite function type. Query bounds hold on every path of the adversary's oracle tree, counted with repetition; adversaries are otherwise unbounded with finite coins.
-- source:
--   D. Boneh, V. Shoup, A Graduate Course in Applied Cryptography, https://toc.cryptobook.us/ (birthday bound / collision resistance of a random oracle; folklore)

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

/-- **Collision resistance of a random oracle.** Every adversary making at most `q` queries
to a uniform random `H : D → R` outputs a collision with probability at most
`(q + 2)(q + 1) / (2 |R|)` (the two output points are counted as queries). -/
theorem collision {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (q : ℕ) (A : OAdv Unit D R (D × D)) (hA : A.Bounded q) :
    advColl A ≤ ((q + 2) * (q + 1) / 2 : ℝ) / Fintype.card R := by
  sorry

end CityROM
