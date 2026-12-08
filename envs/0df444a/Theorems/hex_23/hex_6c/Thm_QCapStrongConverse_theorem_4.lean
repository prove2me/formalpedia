-- Prove2me | Theorems.hex_23.hex_6c.Thm_QCapStrongConverse_theorem_4
-- name    : QCapStrongConverse.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:34.454879+00:00
-- url     : https://prove2.me/theorems/236cbce9-48e2-5985-a65d-04780beecff5
-- title:
--   Theorem 4 — continuity of Rényi capacities: $\lim_{\alpha\searrow1}Q_\alpha(\mathcal N)=Q(\mathcal N)$ and $\lim_{\alpha\searrow1}C_\alpha(\mathcal N)=C(\mathcal N)$
-- statement:
--   For every finite-dimensional quantum channel $\mathcal N$,
--   $$\lim_{\alpha\searrow1}Q_\alpha(\mathcal N)=Q(\mathcal N)\quad\text{and}\quad\lim_{\alpha\searrow1}C_\alpha(\mathcal N)=C(\mathcal N).\qquad(21)$$
--   No dimension restriction: the cases $\dim B=1$ and $\dim E=1$ excluded from Proposition 14 are included. The limits are right-sided ($\alpha\to1^+$, `𝓝[>] 1`).
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: the regularized quantities $Q,C,Q_\alpha,C_\alpha$ defined as $\lim_n\frac1n(\cdot)$ of the one-shot quantities of $\mathcal N^{\otimes n}$ → `Qreg`, `Creg`, `Qalpha`, `Calpha` defined as $\sup_{n\ge1}\frac1n(\cdot)$; reason: all four one-shot quantities are superadditive under product inputs, so by Fekete's lemma the limits exist and equal these suprema (for the Rényi ones this is the content of Eqs. (6)-(7) and (B3)-(B5))
--   - encoding: infima over density operators $\sigma_B$ in (4), (11), (30) → infima over positive definite density operators $\sigma_B$ (`IsPosDefDensity`), on which $\tilde D_\alpha$ is finite; reason: same value: $\tilde D_\alpha(\rho\|\sigma)=+\infty$ unless $\mathrm{supp}\,\rho\subseteq\mathrm{supp}\,\sigma$, and $\sigma_\varepsilon=(1-\varepsilon)\sigma+\varepsilon I/d\ge(1-\varepsilon)\sigma$ gives $\tilde D_\alpha(\rho\|\sigma_\varepsilon)\le\tilde D_\alpha(\rho\|\sigma)-\log(1-\varepsilon)$
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Theorem 4, p. 7, Eq. (21)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Theorem 4 (Continuity of Rényi capacities).** arXiv:2609.08998v1, Theorem 4, p. 7, Eq. (21).
For every finite-dimensional quantum channel `𝒩` (any Stinespring isometry `U`, no dimension
restriction), `lim_{α↘1} Q_α(𝒩) = Q(𝒩)` and `lim_{α↘1} C_α(𝒩) = C(𝒩)`. -/
theorem theorem_4 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) :
    Tendsto (Qalpha U) (𝓝[>] 1) (𝓝 (Qreg U)) ∧
    Tendsto (Calpha U) (𝓝[>] 1) (𝓝 (Creg U)) := by sorry

end QCapStrongConverse
