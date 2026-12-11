-- Prove2me | Theorems.hex_22.hex_6b.Thm_DaviesMFHeis_proposition_3_7
-- name    : DaviesMFHeis.proposition_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:03.783483+00:00
-- url     : https://prove2.me/theorems/226bdf06-f49d-59cc-b771-62145246dea7
-- title:
--   Proposition 3.7 — $\ker\mathcal L_{S_n}=\mathrm{comm}(S_n)$ and $\mathrm{gap}(\mathcal L_{S_n})=\Omega(1)$ for bounded-degree expanders
-- statement:
--   **Proposition 3.7, for every expander family.** Let $\mathcal L_{S_n}(X)=\sum_{(u,v)\in E}(\mathrm{SWAP}_{uv}X\,\mathrm{SWAP}_{uv}-X)$ for a graph $G=([n],E)$ (Eq. (3.19)). For every degree $d\ge1$ and every $\lambda>0$ there is $c>0$ such that for every $n$ and every connected $d$-regular graph $G$ on $[n]$ whose simple random walk has spectral gap at least $\lambda$ ($1-\lambda_2(A_G/d)\ge\lambda$),
--
--   $$\ker(\mathcal L_{S_n})=\mathrm{comm}(S_n)\qquad\text{and}\qquad \mathrm{gap}(\mathcal L_{S_n})\ge c .$$
--
--   Fact 3.6 provides such a family with $d=O(1)$ and $\lambda=\Omega(1)$; this group mixer is compared with $\mathcal L_{\rm loc}$ in Proposition 3.8.
--
--   **Formalization Note** The random-walk gap condition is written in Rayleigh form: $\sum_{uv\in E}(f_u-f_v)^2\ge\lambda d\sum_uf_u^2$ for all $f$ with $\sum_uf_u=0$.
--
--   Differences from the source:
--   - generalization: the explicit O(1)-regular expander family G_n of Fact 3.6 → every connected d-regular graph whose random walk has spectral gap ≥ λ, with c depending only on (d, λ); reason: the family of Fact 3.6 is such a sequence for fixed d and λ; there is no single 'the' family for every n to quantify over
--   - encoding: gap = smallest nonzero eigenvalue of −L (p. 6) → gap valued in EReal: the infimum of −Re μ over the nonzero eigenvalues μ of L (⊤ if there is none); reason: the eigenvalues of the KMS self-adjoint generators are real, so −Re μ is the eigenvalue of −L; EReal only fixes the value on an empty set
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition 3.7, p. 12

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition 3.7** (p. 12), for any graph family as in Fact 3.6: for every degree `d ≥ 1` and
random-walk gap `λ > 0` there is `c > 0` such that for every connected `d`-regular graph `G` on the
sites whose simple random walk has spectral gap `≥ λ`, `ker(L_{S_n}) = comm(S_n)` and
`gap(L_{S_n}) ≥ c`. -/
theorem proposition_3_7 (d : ℕ) (hd : 1 ≤ d) (lam : ℝ) (hlam : 0 < lam) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree d → G.Connected → RWGapGE G d lam →
        LinearMap.ker (LSn G) = commSn n ∧ (c : EReal) ≤ gap (LSn G) := by sorry

end DaviesMFHeis
