-- Prove2me | Theorems.hex_18.hex_ec.Thm_CliffordCert_Optimal_Tools_lecam_chi_square
-- name    : CliffordCert.Optimal.Tools.lecam_chi_square
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:42:17.287072+00:00
-- url     : https://prove2.me/theorems/18ec61ea-8ed6-5e8b-b58a-fa1e515664b4
-- title:
--   Le Cam bound by a symmetrized quantum $\chi^2$ for product channel outputs
-- statement:
--   Let $\Phi_1,\dots,\Phi_m$ be quantum channels from $d\times d$ to $r\times r$ matrices, $\sigma$ a state, and put $S_j=\Phi_j(\sigma)$. Suppose each $S_j$ is positive definite and let $b_j=S_j^{-1/4}$ (a positive definite matrix with $b_j^4S_j=I$). Let $0\preceq E\preceq I$ be an effect on the $m$-fold tensor product, and let $(\rho_z)_{z\in\mathcal Z}$ be a finite nonempty family of states. Write
--   $$p(\tau)=\operatorname{Tr}\Big[E\,\bigotimes_{j=1}^m\Phi_j(\tau)\Big]$$
--   for the acceptance probability. Then
--   $$\Big(p(\sigma)-\frac1{|\mathcal Z|}\sum_z p(\rho_z)\Big)^2\le\frac1{|\mathcal Z|^2}\sum_{z,z'}\ \prod_{j=1}^m\operatorname{Tr}\big[b_j\Phi_j(\rho_z)b_j\,b_j\Phi_j(\rho_{z'})b_j\big]-1.$$
--
--   The right-hand side is the symmetrized quantum $\chi^2$-divergence of the mixture $\frac1{|\mathcal Z|}\sum_z\bigotimes_j\Phi_j(\rho_z)$ from $\bigotimes_j\Phi_j(\sigma)$, written in the Ingster–Suslina product form. The inequality is the point-versus-mixture step of lower bounds for distributed testing: if the mixture is $\chi^2$-close to the null output, no referee effect can separate them.
-- source:
--   Chen–Doosti–Sweke–Wadhwa, Distributed Quantum Property Testing with Quantum Carrier Pigeons, arXiv:2609.08864, Lemma 5.2 and Corollary 5.4 (symmetrized quantum Ingster–Suslina method)

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace CliffordCert.Optimal

theorem Tools.lecam_chi_square {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {m : ℕ} (Φ : Fin m → (Mat I →ₗ[ℂ] Mat J))
    (hΦ : ∀ j, WildeQIT.EntBreaking.IsQuantumChannel (Φ j))
    (σ : Mat I) (hσ : IsState σ) (b : Fin m → Mat J) (hb : ∀ j, (b j).PosDef)
    (hbS : ∀ j, b j * b j * b j * b j * Φ j σ = 1)
    (E : Mat (Fin m → J)) (hE : IsEffect E)
    {Z : Type} [Fintype Z] [Nonempty Z] (ρ : Z → Mat I) (hρ : ∀ z, IsState (ρ z)) :
    (born (tensorStates fun j => Φ j σ) E -
        (∑ z, born (tensorStates fun j => Φ j (ρ z)) E) / (Fintype.card Z : ℝ)) ^ 2 ≤
      (∑ z, ∑ z', ∏ j, (Matrix.trace (b j * Φ j (ρ z) * b j *
          (b j * Φ j (ρ z') * b j))).re) / (Fintype.card Z : ℝ) ^ 2 - 1 := by sorry
end CliffordCert.Optimal
