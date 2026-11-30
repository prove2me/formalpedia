-- Prove2me | Theorems.hex_3d.hex_7f.Thm_SublinearPauli_Fidelity_edge_weight_hypercontractive
-- name    : SublinearPauli.Fidelity.edge_weight_hypercontractive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:57.219985+00:00
-- url     : https://prove2.me/theorems/3d7fa935-e6b2-59d3-93e5-a214991cd47d
-- title:
--   Hypercontractive bound on the random Pauli graph edge weight
-- statement:
--   Let $\lambda=\frac{1+\sqrt{33}}8$, let $O$ be any $2^N\times 2^N$ complex matrix with normalized Pauli coefficients $\hat O(Q)$, and let $\gamma\ge0$. Put $\nu_\gamma(Q)=|\hat O(Q)|^{2/(1+\gamma)}$ and
--
--   $$E_\gamma(O)=\sum_{(Q,Q')\in\mathcal S}\frac{|\hat O(Q)|^{\frac2{1+\gamma}}|\hat O(Q')|^{\frac2{1+\gamma}}}{3^{N-w(Q\cap Q')}}.$$
--
--   Then
--
--   $$E_\gamma(O)\le\Big(\frac43\Big)^N\,4^{N\frac{\lambda-1}{1+\lambda}}\,\|\nu_\gamma\|_{1+\lambda}^2,\qquad \|\nu_\gamma\|_{1+\lambda}^2=\Big(\sum_Q|\hat O(Q)|^{\frac{2(1+\lambda)}{1+\gamma}}\Big)^{\frac2{1+\lambda}}.$$
--
--   Note $4^{N(1-\frac2{1+\lambda})}=4^{N\frac{\lambda-1}{1+\lambda}}$. This is the noise-stability step of Theorem 3: the weighted adjacency matrix equals $\frac43 C$, $C\preceq \mathrm{BSC}_{p^*}^{\otimes 2}$ (Lemma 3), and the resulting Bonami–Beckner form is bounded by hypercontractivity (Lemma 1, $q=2$). Combined with the coefficient constraints it gives Theorem 3, and at $\gamma=\lambda$ it keeps the purity factor needed in Theorem 2.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Sublinear Copies Suffice for Fidelity Estimation with Pauli Measurements, STOC 2027 submission #230, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/230.pdf, proof of Theorem 3, p.14 (inequality after applying Lemma 1)

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear

namespace SublinearPauli.Fidelity

/-- Hypercontractive bound on the edge weight of the random Pauli graph (proof of Theorem 3, p.14):
for every operator `O` and `γ ≥ 0`, with `ν_γ(Q) = |Ô(Q)|^{2/(1+γ)}`,
`E_γ(O) ≤ (4/3)^N 4^{N(1 − 2/(1+λ))} ‖ν_γ‖_{1+λ}²`. -/
theorem edge_weight_hypercontractive {N : ℕ} (O : Op N) (γ : ℝ) (hγ : 0 ≤ γ) :
    energyE γ O ≤ (4 / 3 : ℝ) ^ N * (4 : ℝ) ^ ((N : ℝ) * ((lam - 1) / (1 + lam))) *
      (∑ Q : PauliString N, |coeff O Q| ^ (2 * (1 + lam) / (1 + γ))) ^ (2 / (1 + lam)) := by sorry

end SublinearPauli.Fidelity
