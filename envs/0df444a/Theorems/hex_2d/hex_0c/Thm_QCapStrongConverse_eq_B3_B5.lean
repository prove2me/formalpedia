-- Prove2me | Theorems.hex_2d.hex_0c.Thm_QCapStrongConverse_eq_B3_B5
-- name    : QCapStrongConverse.eq_B3_B5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:34.36398+00:00
-- url     : https://prove2.me/theorems/2d0cdb3f-d88e-56cf-b57b-d440a61f87a7
-- title:
--   Eqs. (B3)-(B5) — superadditivity of $C^{(1)}_\alpha(\mathcal N^{\otimes n})$, existence of $C_\alpha(\mathcal N)=\sup_n\frac1nC^{(1)}_\alpha(\mathcal N^{\otimes n})$
-- statement:
--   Let $\alpha>1$. Additivity of the optimized divergence with fixed classical marginal and product input ensembles give
--   $$C^{(1)}_\alpha(\mathcal N^{\otimes(n+m)})\ge C^{(1)}_\alpha(\mathcal N^{\otimes n})+C^{(1)}_\alpha(\mathcal N^{\otimes m})\qquad(B3)$$
--   for all $n,m\ge1$. Thus the limit $C_\alpha(\mathcal N)=\lim_n\frac1nC^{(1)}_\alpha(\mathcal N^{\otimes n})$ in (12) exists and
--   $$C_\alpha(\mathcal N)=\sup_{n\ge1}\frac1nC^{(1)}_\alpha(\mathcal N^{\otimes n}),\qquad(B4)$$
--   which yields $\frac1nC^{(1)}_\alpha(\mathcal N^{\otimes n})\le C_\alpha(\mathcal N)$ for $n\ge1$ (B5).
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: infima over density operators $\sigma_B$ in (4), (11), (30) → infima over positive definite density operators $\sigma_B$ (`IsPosDefDensity`), on which $\tilde D_\alpha$ is finite; reason: same value: $\tilde D_\alpha(\rho\|\sigma)=+\infty$ unless $\mathrm{supp}\,\rho\subseteq\mathrm{supp}\,\sigma$, and $\sigma_\varepsilon=(1-\varepsilon)\sigma+\varepsilon I/d\ge(1-\varepsilon)\sigma$ gives $\tilde D_\alpha(\rho\|\sigma_\varepsilon)\le\tilde D_\alpha(\rho\|\sigma)-\log(1-\varepsilon)$
--   - encoding: $C_\alpha(\mathcal N):=\lim_n\frac1nC^{(1)}_\alpha(\mathcal N^{\otimes n})$ (12) → `Calpha U α` $=\sup_{n\ge1}\frac1nC^{(1)}_\alpha(\mathcal N^{\otimes n})$ and the clause `Tendsto … (𝓝 (Calpha U α))`; reason: with this encoding (B4) holds by definition and its content, lim = sup, is the Tendsto clause
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Eqs., p. 22, Eqs. (B3)-(B5)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Eqs. (B3)–(B5) (existence of the Rényi classical capacity).** arXiv:2609.08998v1,
Eqs. (B3)–(B5), p. 22. For `α > 1`: (B3)
`C^{(1)}_α(𝒩^{⊗(n+m)}) ≥ C^{(1)}_α(𝒩^{⊗n}) + C^{(1)}_α(𝒩^{⊗m})` for all `n, m ≥ 1`; the limit in (12)
exists and (B4) `C_α(𝒩) = sup_{n ≥ 1} (1/n) C^{(1)}_α(𝒩^{⊗n})`; hence (B5)
`(1/n) C^{(1)}_α(𝒩^{⊗n}) ≤ C_α(𝒩)` for every `n ≥ 1`. -/
theorem eq_B3_B5 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (α : ℝ) (hα : 1 < α) :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      C1alpha (tensorPow U n) α + C1alpha (tensorPow U m) α ≤ C1alpha (tensorPow U (n + m)) α) ∧
    Tendsto (fun n : ℕ => C1alpha (tensorPow U (n + 1)) α / ((n : ℝ) + 1)) atTop
      (𝓝 (Calpha U α)) ∧
    Calpha U α = (⨆ n : ℕ, C1alpha (tensorPow U (n + 1)) α / ((n : ℝ) + 1)) ∧
    ∀ n : ℕ, 1 ≤ n → C1alpha (tensorPow U n) α / n ≤ Calpha U α := by sorry

end QCapStrongConverse
