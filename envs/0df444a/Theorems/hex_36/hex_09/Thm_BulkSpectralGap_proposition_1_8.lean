-- Prove2me | Theorems.hex_36.hex_09.Thm_BulkSpectralGap_proposition_1_8
-- name    : BulkSpectralGap.proposition_1_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:48:16.232667+00:00
-- url     : https://prove2.me/theorems/360957aa-ebcc-5629-98be-b9e4514573b2
-- title:
--   Proposition 1.8 — dynamical criterion for a locally non-degenerate bulk gap
-- statement:
--   Let $(\mathcal A,\tau_F,\delta_F)$ be the dynamical system of a finite-range interaction, $\omega$ a KMS ground state with GNS representation $(\mathcal H_\omega,\pi_\omega,\Omega_\omega)$ and bulk Hamiltonian $H_\omega$, and $\gamma>0$. Then $\omega$ has a locally non-degenerate bulk spectral gap of at least $\gamma$, i.e. $\ker H_\omega=\operatorname{span}\{\Omega_\omega\}$ and $\operatorname{Spec}(H_\omega)\cap(0,\gamma)=\emptyset$, if and only if
--   $$-i\,\omega\big(a^*\delta_F(a)\big)\ \ge\ \gamma\,\big(\omega(a^*a)-|\omega(a)|^2\big)\qquad\text{for all local }a.\tag{S13}$$
--
--   The criterion turns a spectral property of the GNS Hamiltonian into inequalities on the state alone, which the SDP hierarchy of Section 2 relaxes.
--
--   Differences from the source:
--   - generalization: the lattice $\mathbb Z^D$ with $\Lambda(L)=\{-L,\dots,L\}^D$ and $\operatorname{diam}(S)\le l$ in the lattice metric → any site set with an $\mathbb N$-valued pseudometric whose closed balls about a fixed site are the regions $\Lambda(L)$, and $\operatorname{diam}(S)\le l$ in that metric; reason: Remark 2.6: the arguments use only this structure; $\mathbb Z^D$ with the sup-distance is an instance with the same $\Lambda(L)$, and a diameter bound $l$ in the $\ell^1$ lattice metric implies the same bound for the sup-distance
--   - encoding: states $\omega$ of the quasi-local algebra $\mathcal A$; conditions for all $a$ in the domain of $\delta_F$ → consistent families of normalized positive linear functionals on the local algebras $\mathcal A_S$; conditions for all $a\in\mathcal A_{\mathrm{loc}}$; reason: a state of $\mathcal A$ is determined by and extends uniquely from its restriction to $\mathcal A_{\mathrm{loc}}$, and $\mathcal A_{\mathrm{loc}}$ is a core for $\delta_F$ (p. 13)
--   - encoding: the GNS representation $(\mathcal H_\omega,\pi_\omega,\Omega_\omega)$ and $H_\omega$ of Proposition 1.4 → every GNS triple of $\omega$, and $H_\omega$ := the closure of $\pi(a)\Omega\mapsto -i\pi(\delta_F(a))\Omega$ on $\pi(\mathcal A_{\mathrm{loc}})\Omega$; reason: GNS triples are unitarily equivalent and the spectral conditions are invariant; for a KMS ground state this closure is the positive self-adjoint operator of Eq. (S10), for which $\pi(\mathcal A_{\mathrm{loc}})\Omega$ is a core
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Proposition 1.8, p. 15

import Mathlib
import Definitions.hex_eb.hex_79.Def_BulkSpectralGap_BulkHamiltonian

namespace BulkSpectralGap

/-- **Proposition 1.8** (arXiv:2606.03836v5, p. 15; dynamical criterion). Let `D` be a dynamical
system induced by a finite-range interaction and `ω` a KMS ground state. For `γ > 0`, `ω` has a
locally non-degenerate bulk spectral gap of at least `γ` (Definition 1.7: `ker H_ω = span{Ω_ω}`
and `Spec(H_ω) ∩ (0, γ) = ∅`) if and only if
`−iω(a^*δ_F(a)) ≥ γ (ω(a^*a) − |ω(a)|²)` (Eq. (S13)) for every local observable `a`. -/
theorem proposition_1_8 {V Q : Type} [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (D : Dyn V Q) (hD : D.IsValid) (ω : Functional V Q) (hω : D.IsKMSGroundState ω)
    (γ : ℝ) (hγ : 0 < γ) :
    HasLocNondegGap D ω γ ↔ D.GapIneq ω γ := by sorry

end BulkSpectralGap
