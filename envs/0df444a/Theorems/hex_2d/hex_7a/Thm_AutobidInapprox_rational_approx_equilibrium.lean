-- Prove2me | Theorems.hex_2d.hex_7a.Thm_AutobidInapprox_rational_approx_equilibrium
-- name    : AutobidInapprox.rational_approx_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:50:20.017472+00:00
-- url     : https://prove2.me/theorems/2d7ad126-1b6d-5ab8-8cf9-410c99d15986
-- title:
--   Rational $\beta$-approximate equilibria exist where every exact equilibrium is irrational
-- statement:
--   The paper motivates approximate autobidding equilibria (Definition 2.5) by the observation in footnote 5 that exact equilibria can be supported on irrational numbers. This theorem shows that the relaxation does remove the irrationality in a concrete instance.
--
--   Consider the plain instance with two autobidders, three items, multiplier cap $M=4$, and rational values
--   $$v=\begin{pmatrix}1&1&0\\0&2&1\end{pmatrix}.$$
--   Its unique exact equilibrium has $m_0=(5+\sqrt5)/2$ (see `AutobidInapprox.irrational_equilibrium`). Nevertheless, for every $\beta>0$ there is a $\beta$-approximate autobidding equilibrium $(\boldsymbol m,\boldsymbol x)$ in the sense of Definition 2.5 in which every multiplier $m_i$ and every allocation $x_{ij}$ is a rational number.
--
--   So an exact solution may be impossible to output in finite precision, while arbitrarily good approximate solutions with rational descriptions always exist here.
--
--   **Formalization Note** The witnesses are $\mathbb Q$-valued functions $m$ and $x$, coerced to $\mathbb R$ when plugged into `IsApproxEquilibrium`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, p. 9, footnote 5 (citing Filos-Ratsikas et al. 2024), and the motivation of Definition 2.5 (p. 9); the concrete instance is ours

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Rational approximate equilibria exist where exact ones are irrational** (arXiv:2602.09110v1,
p. 9: footnote 5 and the motivation of Definition 2.5). For the plain instance with values
`v = ((1,1,0),(0,2,1))` and `M = 4`, whose unique exact equilibrium is irrational
(`irrational_equilibrium`), for every `β > 0` there is a `β`-approximate autobidding equilibrium
(Definition 2.5) whose multipliers and allocations are all rational. -/
theorem rational_approx_equilibrium (β : ℝ) (hβ : 0 < β) :
    ∃ (m : Fin 2 → ℚ) (x : Fin 2 → Fin 3 → ℚ),
      (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
        Instance (Fin 2) (Fin 3)).IsApproxEquilibrium β (fun i => (m i : ℝ))
          (fun i j => (x i j : ℝ)) := by
  sorry

end AutobidInapprox
