-- Prove2me | Theorems.hex_35.hex_ae.Thm_CityROM_ro_prf
-- name    : CityROM.ro_prf
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:52.767542+00:00
-- url     : https://prove2.me/theorems/35ae3dc9-2d59-5b1f-bcec-68f53bed0698
-- title:
--   A random oracle keyed by a secret is a PRF
-- statement:
--   Let $K,X,Y$ be finite sets, $k$ uniform in $K$ and $H:K\times X\to Y$ a uniformly random function. An adversary $\mathcal A$ has two oracles: $F(x)$, answered by $H(k,x)$ in the real world and by an independent uniform function $\rho:X\to Y$ in the ideal world, and the random oracle $H$ itself. If $\mathcal A$ makes at most $q$ queries in total (to $F$ and to $H$), then
--   $$\mathrm{Adv}^{\mathrm{prf}}(\mathcal A)=\bigl|\Pr[\mathcal A\to1\mid\text{real}]-\Pr[\mathcal A\to1\mid\text{ideal}]\bigr|\le\frac{q}{|K|}.$$
--
--   **Formalization Note** Probabilities are normalized counts over finite types (`prob`, $0$ on an empty type); the random oracle is a uniform element of the finite function type. Query bounds hold on every path of the adversary's oracle tree, counted with repetition; adversaries are otherwise unbounded with finite coins.
-- source:
--   D. Boneh, V. Shoup, A Graduate Course in Applied Cryptography, https://toc.cryptobook.us/ (the keyed random oracle $H(k,x)$ is a PRF; folklore)

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

/-- **A random oracle keyed by a secret is a PRF.** `F(k, x) = H(k, x)` with uniform
`k ∈ K` and uniform `H : K × X → Y`: every adversary making at most `q` queries in total
(to `F` and to `H`) has advantage at most `q / |K|`. -/
theorem ro_prf {K X Y : Type} [Fintype K] [Fintype X] [Fintype Y] [DecidableEq K]
    [DecidableEq X] (q : ℕ) (A : OAdv Unit (X ⊕ (K × X)) Y Bool) (hA : A.Bounded q) :
    advPRF A ≤ (q : ℝ) / Fintype.card K := by
  sorry

end CityROM
