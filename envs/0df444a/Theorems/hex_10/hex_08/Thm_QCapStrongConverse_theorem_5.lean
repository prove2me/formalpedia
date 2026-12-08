-- Prove2me | Theorems.hex_10.hex_08.Thm_QCapStrongConverse_theorem_5
-- name    : QCapStrongConverse.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:08.587803+00:00
-- url     : https://prove2.me/theorems/10086bf4-e0d9-57f0-b274-a93b788920d7
-- title:
--   Theorem 5 — exponential strong converses: exact exponents (24)-(25), strictly positive above $Q(\mathcal N)$ and $C(\mathcal N)$
-- statement:
--   For every finite-dimensional quantum channel $\mathcal N$ and every $r\ge0$,
--   $$E_{sc,eg}(r,\mathcal N)=\sup_{\alpha>1}\frac{\alpha-1}{\alpha}[r-Q_\alpha(\mathcal N)],\qquad(24)$$
--   $$E_{sc,c}(r,\mathcal N)=\sup_{\alpha>1}\frac{\alpha-1}{\alpha}[r-C_\alpha(\mathcal N)].\qquad(25)$$
--   The first exponent is strictly positive for $r>Q(\mathcal N)$, and the second is strictly positive for $r>C(\mathcal N)$. Here $E_{sc,eg}(r,\mathcal N)=\lim_n-\frac1n\log F^\star_{eg}(n,r)$ and $E_{sc,c}(r,\mathcal N)=\lim_n-\frac1n\log P^\star_s(n,r)$ (22)-(23), with $F^\star_{eg}$, $P^\star_s$ the supremal performances of codes with $M\ge2^{nr}$. In Lean: (i), (ii) the sequences converge to the two formulas; (iii) $Q(\mathcal N)<r$ implies the formula (24) is positive; (iv) $C(\mathcal N)<r$ implies the formula (25) is positive.
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: the regularized quantities $Q,C,Q_\alpha,C_\alpha$ defined as $\lim_n\frac1n(\cdot)$ of the one-shot quantities of $\mathcal N^{\otimes n}$ → `Qreg`, `Creg`, `Qalpha`, `Calpha` defined as $\sup_{n\ge1}\frac1n(\cdot)$; reason: all four one-shot quantities are superadditive under product inputs, so by Fekete's lemma the limits exist and equal these suprema (for the Rényi ones this is the content of Eqs. (6)-(7) and (B3)-(B5))
--   - encoding: infima over density operators $\sigma_B$ in (4), (11), (30) → infima over positive definite density operators $\sigma_B$ (`IsPosDefDensity`), on which $\tilde D_\alpha$ is finite; reason: same value: $\tilde D_\alpha(\rho\|\sigma)=+\infty$ unless $\mathrm{supp}\,\rho\subseteq\mathrm{supp}\,\sigma$, and $\sigma_\varepsilon=(1-\varepsilon)\sigma+\varepsilon I/d\ge(1-\varepsilon)\sigma$ gives $\tilde D_\alpha(\rho\|\sigma_\varepsilon)\le\tilde D_\alpha(\rho\|\sigma)-\log(1-\varepsilon)$
--   - encoding: $E_{sc,eg}(r,\mathcal N)=\lim_n-\frac1n\log F^\star_{eg}(n,r)$ and $E_{sc,c}(r,\mathcal N)=\lim_n-\frac1n\log P^\star_s(n,r)$ → `Tendsto (egExpSeq U r) atTop (𝓝 ·)` and `Tendsto (cExpSeq U r) atTop (𝓝 ·)`, the sequences indexed from $n=1$; reason: Tendsto states existence and value of the limit together, as the paper's lim does
--   - encoding: a quantum channel (input space of dimension at least one) → `[Nonempty A]`; reason: excludes only the zero-dimensional input space, which is not a quantum system; without it no code exists and the formula side is not the exponent
--   - encoding: 'the first (second) exponent is strictly positive' → strict positivity of the formula $\sup_{\alpha>1}\frac{\alpha-1}{\alpha}[r-Q_\alpha]$ (resp. with $C_\alpha$); reason: by clauses (i) and (ii) the exponents equal these formulas
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Theorem 5, p. 7, Eqs. (24)-(25)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
import Definitions.hex_5d.hex_d2.Def_QCapStrongConverse_Codes

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Theorem 5 (Exponential strong converses).** arXiv:2609.08998v1, Theorem 5, p. 7,
Eqs. (24)–(25). For every finite-dimensional quantum channel `𝒩` (any Stinespring isometry `U`)
and every `r ≥ 0`:
(i) `E_sc,eg(r, 𝒩) = lim_n −(1/n) log F⋆_eg(n, r)` exists and equals
`sup_{α>1} ((α − 1)/α)[r − Q_α(𝒩)]` (24);
(ii) `E_sc,c(r, 𝒩) = lim_n −(1/n) log P⋆_s(n, r)` exists and equals
`sup_{α>1} ((α − 1)/α)[r − C_α(𝒩)]` (25);
(iii) the first exponent is strictly positive for `r > Q(𝒩)`;
(iv) the second exponent is strictly positive for `r > C(𝒩)`. -/
theorem theorem_5 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Nonempty A]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (egExpSeq U r) atTop (𝓝 (expFormula (Qalpha U) r)) ∧
    Tendsto (cExpSeq U r) atTop (𝓝 (expFormula (Calpha U) r)) ∧
    (Qreg U < r → 0 < expFormula (Qalpha U) r) ∧
    (Creg U < r → 0 < expFormula (Calpha U) r) := by sorry

end QCapStrongConverse
