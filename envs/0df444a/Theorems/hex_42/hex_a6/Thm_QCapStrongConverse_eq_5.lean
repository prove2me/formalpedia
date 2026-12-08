-- Prove2me | Theorems.hex_42.hex_a6.Thm_QCapStrongConverse_eq_5
-- name    : QCapStrongConverse.eq_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:11:15.748562+00:00
-- url     : https://prove2.me/theorems/42a657c6-9080-5938-a307-ef38252e5a02
-- title:
--   Eq. (5) — one-shot entanglement-generation converse $F_{eg}\le2^{-\frac{\alpha-1}{\alpha}[\log M-Q^{(1)}_\alpha(\mathcal N^{\otimes n})]}$
-- statement:
--   For every $(n,M)$ entanglement-generation code (a preparation $\rho_{RA^n}$ with $\dim R=M$ and a decoder $\mathcal D:B^n\to B_0$, $\dim B_0=M$) and every $\alpha>1$,
--   $$F_{eg}\le2^{-\frac{\alpha-1}{\alpha}[\log M-Q^{(1)}_\alpha(\mathcal N^{\otimes n})]}.\qquad(5)$$
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: infima over density operators $\sigma_B$ in (4), (11), (30) → infima over positive definite density operators $\sigma_B$ (`IsPosDefDensity`), on which $\tilde D_\alpha$ is finite; reason: same value: $\tilde D_\alpha(\rho\|\sigma)=+\infty$ unless $\mathrm{supp}\,\rho\subseteq\mathrm{supp}\,\sigma$, and $\sigma_\varepsilon=(1-\varepsilon)\sigma+\varepsilon I/d\ge(1-\varepsilon)\sigma$ gives $\tilde D_\alpha(\rho\|\sigma_\varepsilon)\le\tilde D_\alpha(\rho\|\sigma)-\log(1-\varepsilon)$
--   - encoding: a decoder / local channel (CPTP map) → `KrausChannel X Y`: finitely many Kraus operators with $\sum_j K_j^\dagger K_j=1$, acting as $\sum_j (1_R\otimes K_j)\rho(1_R\otimes K_j)^\dagger$ on a reference; reason: every finite-dimensional CPTP map has such a Kraus form
--   - encoding: an $(n,M)$ code → $n\ge1$, $M\ge1$, reference and decoder output `Fin M`; reason: a code has at least one channel use and one message
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Eq., p. 3

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
import Definitions.hex_5d.hex_d2.Def_QCapStrongConverse_Codes

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Eq. (5) (one-shot entanglement-generation converse).** arXiv:2609.08998v1, Eq. (5), p. 3.
For every `n ≥ 1`, every `(n, M)` entanglement-generation code `(ρ_{RAⁿ}, 𝒟)` (`M ≥ 1`) and every
`α > 1`, `F_eg ≤ 2^{−((α−1)/α)[log M − Q^{(1)}_α(𝒩^{⊗n})]}`. -/
theorem eq_5 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (n : ℕ) (hn : 1 ≤ n) (M : ℕ) (hM : 1 ≤ M)
    (ρ : Matrix (Fin M × (Fin n → A)) (Fin M × (Fin n → A)) ℂ) (hρ : IsDensity ρ)
    (D : KrausChannel (Fin n → B) (Fin M)) (α : ℝ) (hα : 1 < α) :
    egFidelity U n M ρ D ≤
      (2 : ℝ) ^ (-((α - 1) / α) * (Real.logb 2 M - Q1alpha (tensorPow U n) α)) := by sorry

end QCapStrongConverse
