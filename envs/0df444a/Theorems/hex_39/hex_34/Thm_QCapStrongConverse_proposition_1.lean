-- Prove2me | Theorems.hex_39.hex_34.Thm_QCapStrongConverse_proposition_1
-- name    : QCapStrongConverse.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:11:09.336905+00:00
-- url     : https://prove2.me/theorems/3934968a-d270-5454-bde2-485702bb4fc5
-- title:
--   Proposition 1 — Arimoto converse for entanglement generation $F_{eg}\le2^{-n\frac{\alpha-1}{\alpha}[r-Q_\alpha(\mathcal N)]}$
-- statement:
--   For every $\alpha>1$, the fidelity of every $(n,2^{nr})$ entanglement-generation code satisfies
--   $$F_{eg}\le2^{-n\frac{\alpha-1}{\alpha}[r-Q_\alpha(\mathcal N)]}.\qquad(8)$$
--   Here an $(n,2^{nr})$ code is an $(n,M)$ code ($n\ge1$, $M\ge1$) and $r=n^{-1}\log M$ is its rate.
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: the regularized quantities $Q,C,Q_\alpha,C_\alpha$ defined as $\lim_n\frac1n(\cdot)$ of the one-shot quantities of $\mathcal N^{\otimes n}$ → `Qreg`, `Creg`, `Qalpha`, `Calpha` defined as $\sup_{n\ge1}\frac1n(\cdot)$; reason: all four one-shot quantities are superadditive under product inputs, so by Fekete's lemma the limits exist and equal these suprema (for the Rényi ones this is the content of Eqs. (6)-(7) and (B3)-(B5))
--   - encoding: infima over density operators $\sigma_B$ in (4), (11), (30) → infima over positive definite density operators $\sigma_B$ (`IsPosDefDensity`), on which $\tilde D_\alpha$ is finite; reason: same value: $\tilde D_\alpha(\rho\|\sigma)=+\infty$ unless $\mathrm{supp}\,\rho\subseteq\mathrm{supp}\,\sigma$, and $\sigma_\varepsilon=(1-\varepsilon)\sigma+\varepsilon I/d\ge(1-\varepsilon)\sigma$ gives $\tilde D_\alpha(\rho\|\sigma_\varepsilon)\le\tilde D_\alpha(\rho\|\sigma)-\log(1-\varepsilon)$
--   - encoding: a decoder / local channel (CPTP map) → `KrausChannel X Y`: finitely many Kraus operators with $\sum_j K_j^\dagger K_j=1$, acting as $\sum_j (1_R\otimes K_j)\rho(1_R\otimes K_j)^\dagger$ on a reference; reason: every finite-dimensional CPTP map has such a Kraus form
--   - reading: an $(n,2^{nr})$ code → an $(n,M)$ code with $M\ge1$ messages and rate $r=\frac1n\log_2 M$; reason: p. 4: 'Writing $M=2^{nr}$ defines the rate $r=n^{-1}\log M$'; the bound is then stated for every code at its own rate
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Proposition 1, p. 4, Eq. (8)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
import Definitions.hex_5d.hex_d2.Def_QCapStrongConverse_Codes

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Proposition 1 (Arimoto converse for entanglement generation).** arXiv:2609.08998v1,
Proposition 1, p. 4, Eq. (8). For every `α > 1`, the fidelity of every `(n, 2^{nr})`
entanglement-generation code satisfies `F_eg ≤ 2^{−n((α−1)/α)[r − Q_α(𝒩)]}`; here an
`(n, 2^{nr})` code is an `(n, M)` code with `M ≥ 1` and rate `r = n⁻¹ log M` (p. 4). -/
theorem proposition_1 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (α : ℝ) (hα : 1 < α) (n : ℕ) (hn : 1 ≤ n)
    (M : ℕ) (hM : 1 ≤ M)
    (ρ : Matrix (Fin M × (Fin n → A)) (Fin M × (Fin n → A)) ℂ) (hρ : IsDensity ρ)
    (D : KrausChannel (Fin n → B) (Fin M)) :
    egFidelity U n M ρ D ≤
      (2 : ℝ) ^ (-(n : ℝ) * ((α - 1) / α) * (Real.logb 2 M / n - Qalpha U α)) := by sorry

end QCapStrongConverse
