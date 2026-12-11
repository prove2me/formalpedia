-- Prove2me | Theorems.hex_3b.hex_42.Thm_MFInterchange_piBeta_pos_sum_one
-- name    : MFInterchange.piBeta_pos_sum_one
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T03:38:28.402059+00:00
-- url     : https://prove2.me/theorems/3b421c3e-aef8-541d-8403-c51f20167931
-- title:
--   The Young-diagram weights of the interchange Gibbs state form a positive probability vector
-- statement:
--   Let $\rho_\beta=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$ be the Gibbs state of the mean-field interchange Hamiltonian on $(\mathbb C^d)^{\otimes n}$ and let $\Pi_\lambda$ be the Schur–Weyl isotypic projectors, indexed by Young diagrams $\lambda\vdash n$ with at most $d$ rows. Then $\pi_\beta(\lambda)=\mathrm{Re}\,\mathrm{Tr}(\rho_\beta\Pi_\lambda)$ is strictly positive for every $\lambda$ and $\sum_\lambda\pi_\beta(\lambda)=1$. Proof: $\sum_\lambda\Pi_\lambda=1$ and $\mathrm{Tr}\rho_\beta=1$ give the sum; $H=\sum_\lambda E_\lambda\Pi_\lambda$ (Proposition 2.2) gives $\rho_\beta\Pi_\lambda=e^{-\beta E_\lambda}\Pi_\lambda/Z_\beta$, so $\pi_\beta(\lambda)=e^{-\beta E_\lambda}\mathrm{Tr}\Pi_\lambda/Z_\beta>0$ since $\Pi_\lambda\neq0$. (This is also part of Corollary 3.4, which however requires a Gell–Mann family as an argument.)

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

theorem piBeta_pos_sum_one (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (hβ : 0 < β) :
    (∀ lam : Omega d n, 0 < piβ β lam) ∧ ∑ lam : Omega d n, piβ β lam = 1 := by sorry

end MFInterchange
