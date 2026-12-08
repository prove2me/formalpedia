-- Prove2me | Theorems.hex_24.hex_3e.Thm_CityROM_preimage
-- name    : CityROM.preimage
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:52.729405+00:00
-- url     : https://prove2.me/theorems/243e86d9-f93c-5780-89c8-4673a07fd7a8
-- title:
--   Preimage and second-preimage resistance of a random oracle
-- statement:
--   Let $H:D\to R$ be a uniformly random function on finite sets, and let $\mathcal A,\mathcal B$ be oracle adversaries making at most $q$ queries each.
--   1. **Preimage.** For $y$ uniform in $R$ and independent of $H$, $\Pr\bigl[H(\mathcal A^H(y))=y\bigr]\le\dfrac{q+1}{|R|}$.
--   2. **Second preimage.** For $x_0$ uniform in $D$ and $x=\mathcal B^H(x_0)$, $\Pr\bigl[x\neq x_0\ \wedge\ H(x)=H(x_0)\bigr]\le\dfrac{q+1}{|R|}$.
--
--   The preimage target is a uniform point of $R$, independent of $H$ (not the image of a uniform domain point).
--
--   **Formalization Note** Probabilities are normalized counts over finite types (`prob`, $0$ on an empty type); the random oracle is a uniform element of the finite function type. Query bounds hold on every path of the adversary's oracle tree, counted with repetition; adversaries are otherwise unbounded with finite coins.
-- source:
--   D. Boneh, V. Shoup, A Graduate Course in Applied Cryptography, https://toc.cryptobook.us/ (one-wayness / second-preimage resistance of a random oracle; folklore)

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

/-- **Preimage and second-preimage resistance of a random oracle.** Every adversary making at
most `q` queries to a uniform random `H : D → R` inverts a uniform independent target
`y ∈ R`, and finds a second preimage of a uniform `x₀ ∈ D`, each with probability at most
`(q + 1) / |R|`. -/
theorem preimage {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (q : ℕ) (A : OAdv R D R D) (hA : A.Bounded q) (B : OAdv D D R D) (hB : B.Bounded q) :
    advPre A ≤ ((q : ℝ) + 1) / Fintype.card R ∧ advSec B ≤ ((q : ℝ) + 1) / Fintype.card R := by
  sorry

end CityROM
