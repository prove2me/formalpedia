-- Prove2me | Theorems.hex_33.hex_c5.Thm_CityROM_lazy_eager
-- name    : CityROM.lazy_eager
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:11:40.022601+00:00
-- url     : https://prove2.me/theorems/33c5d619-aaef-53d2-a121-326856259d00
-- title:
--   Lazy and eager sampling of a random oracle agree
-- statement:
--   Let $D$ and $R$ be finite sets, $R$ nonempty, and let $c$ be an oracle algorithm with queries in $D$ and answers in $R$ that makes at most $q$ queries on every execution path. **Eager sampling** runs $c$ against a uniformly random function $H:D\to R$. **Lazy sampling** runs $c$ with an initially empty table: a query already in the table is answered from it, and the $\ell$-th fresh query is answered with $t_\ell$, where $t\in R^q$ is a uniform tape. For every event $E$ on the output of $c$,
--   $$\Pr_{H\gets R^D}\bigl[E(c^H)\bigr]=\Pr_{t\gets R^q}\bigl[E(\mathrm{lazy}_t(c))\bigr].$$
--   This is the bridge between the eager model used in the other statements and the lazily sampled oracle that game-hopping proofs simulate.
--
--   **Formalization Note** Probabilities are normalized counts over finite types (`prob`, $0$ on an empty type); the random oracle is a uniform element of the finite function type. Query bounds hold on every path of the adversary's oracle tree, counted with repetition; adversaries are otherwise unbounded with finite coins.
-- source:
--   D. Boneh, V. Shoup, A Graduate Course in Applied Cryptography, https://toc.cryptobook.us/ (lazy sampling of random oracles; folklore)

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

/-- **Eager and lazy sampling agree.** For every oracle computation `c` making at most
`q` queries on every path and every event `E` on its output, running `c` against a uniform
random function `H : D → R` and running it with lazy sampling from a uniform tape
`t : Fin q → R` give `E` the same probability. -/
theorem lazy_eager {D R α : Type} [Fintype D] [Fintype R] [DecidableEq D] [Inhabited R]
    (q : ℕ) (c : OComp D R α) (hc : c.Bounded q) (E : α → Prop) :
    prob (fun H : D → R => E (c.eval H)) = prob (fun t : Fin q → R => E (c.lazy t [])) := by
  sorry

end CityROM
