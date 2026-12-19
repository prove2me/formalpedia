-- Prove2me | Theorems.hex_0e.hex_26.Thm_AutobidInapprox_responsive_sequence_exists
-- name    : AutobidInapprox.responsive_sequence_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:47:28.388958+00:00
-- url     : https://prove2.me/theorems/0e266c84-54d7-5d9f-a5e4-4ddb86c8057a
-- title:
--   Responsive learning sequences always exist (the Theorem 4.9 search problem is total)
-- statement:
--   Theorem 4.9 shows that it is NP-hard to compute an $(\alpha,\beta,\mu)$-approximate responsive learning sequence whose welfare is near-optimal. This result shows that the underlying search problem is total: responsive learning sequences exist for every instance and every horizon.
--
--   **Setting.** Consider $n\ge1$ autobidders and $k$ items sold in parallel second-price auctions without reserve prices. Values satisfy $v_{ij}\ge0$, and multipliers are capped at $M\ge1$. Fix a horizon $T\ge1$, approximation parameters $\alpha,\beta\ge0$, and a safety margin $0<\mu<1$.
--
--   **Statement.** There is a sequence $(\boldsymbol m^{(1)},\boldsymbol x^{(1)}),\dots,(\boldsymbol m^{(T)},\boldsymbol x^{(T)})$ that is an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7). That is:
--
--   1. it is a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1);
--   2. every multiplier stays above the safe multiplier $m_{\mathrm{safe},i}$;
--   3. the responsiveness condition (10) holds for some constant $c>0$.
--
--   **Role.** Hardness of approximation is meaningful only for problems that always have solutions. A sequence is obtained by repeating an [equilibrium above the safe multipliers](p2m:theorem/b7aa4715-ceef-5eb0-b679-a0ed3a8663de); such a repeated equilibrium is responsive by [equilibrium_responsive](p2m:theorem/f2b392fb-3d71-5170-a6f0-22b4bd156a76).
--
--   **Formalization Note.** The instance is assumed `Valid` and `NoReserve` with `Nonempty N`. The conclusion is `∃ m x, I.IsResponsive T α β μ m x`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.7 (p. 21), Theorem 4.9 (p. 22)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

namespace AutobidInapprox

/-- **Responsive learning sequences always exist** (arXiv:2602.09110v1, Definition 4.7, p. 21, and
Theorem 4.9, p. 22: the search problem whose hardness Theorem 4.9 establishes is total). For an
instance with at least one autobidder, no reserve prices, nonnegative values and `M ≥ 1`, and for
all `T ≥ 1`, `α, β ≥ 0` and `0 < μ < 1`, there is an `(α, β, μ)`-approximate responsive learning
sequence of length `T`. -/
theorem responsive_sequence_exists {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (α β μ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ), I.IsResponsive T α β μ m x := by
  sorry

end AutobidInapprox
