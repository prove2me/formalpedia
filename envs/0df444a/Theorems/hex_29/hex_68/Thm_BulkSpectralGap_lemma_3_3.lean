-- Prove2me | Theorems.hex_29.hex_68.Thm_BulkSpectralGap_lemma_3_3
-- name    : BulkSpectralGap.lemma_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:48:51.656033+00:00
-- url     : https://prove2.me/theorems/296824cb-4039-59af-b9fd-fbfa89c27ff6
-- title:
--   Lemma 3.3 — the XY chain has the unique KMS ground state $\nu$ and $\operatorname{Spec}(H_\nu)=[0,\infty)$
-- statement:
--   Consider the qubit chain on $\mathbb Z$ whose nearest-neighbour interaction is the projection
--   $$q=|11\rangle\langle11|+\tfrac12\big(|01\rangle-|10\rangle\big)\big(\langle01|-\langle10|\big)\tag{S60}$$
--   (the dynamical system $(\mathcal Q,\tau_q,\delta_q)$). Then:
--
--   1. the product state $\nu=\bigotimes_i|0\rangle$ is a KMS ground state, and it is the only one;
--   2. its bulk Hamiltonian satisfies $\operatorname{Spec}(H_\nu)=[0,\infty)$.
--
--   In the halting case of Theorem 3.1 every KMS ground state contains a copy of this system, which forces its spectrum to be $[0,\infty)$.
--
--   Differences from the source:
--   - encoding: states $\omega$ of the quasi-local algebra $\mathcal A$; conditions for all $a$ in the domain of $\delta_F$ → consistent families of normalized positive linear functionals on the local algebras $\mathcal A_S$; conditions for all $a\in\mathcal A_{\mathrm{loc}}$; reason: a state of $\mathcal A$ is determined by and extends uniquely from its restriction to $\mathcal A_{\mathrm{loc}}$, and $\mathcal A_{\mathrm{loc}}$ is a core for $\delta_F$ (p. 13)
--   - encoding: the GNS representation $(\mathcal H_\omega,\pi_\omega,\Omega_\omega)$ and $H_\omega$ of Proposition 1.4 → every GNS triple of $\omega$, and $H_\omega$ := the closure of $\pi(a)\Omega\mapsto -i\pi(\delta_F(a))\Omega$ on $\pi(\mathcal A_{\mathrm{loc}})\Omega$; reason: GNS triples are unitarily equivalent and the spectral conditions are invariant; for a KMS ground state this closure is the positive self-adjoint operator of Eq. (S10), for which $\pi(\mathcal A_{\mathrm{loc}})\Omega$ is a core
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Lemma 3.3, p. 27 (proof pp. 27-29)

import Mathlib
import Definitions.hex_fa.hex_78.Def_BulkSpectralGap_Construction
import Definitions.hex_eb.hex_79.Def_BulkSpectralGap_BulkHamiltonian

namespace BulkSpectralGap

/-- **Lemma 3.3** (arXiv:2606.03836v5, p. 27; spectrum of the XY interaction). The qubit chain on
`ℤ` with nearest-neighbour term `q` of Eq. (S60) has the unique KMS ground state `ν = ⊗|0⟩`, and
its bulk Hamiltonian satisfies `Spec(H_ν) = [0, ∞)`. -/
theorem lemma_3_3 :
    (xyDyn.IsKMSGroundState nu ∧
      ∀ ω : Functional ℤ (Fin 2), xyDyn.IsKMSGroundState ω →
        ∀ (S : Finset ℤ) (a : Obs (Fin 2) S), ω.φ S a = nu.φ S a) ∧
    SpecIsHalfLine xyDyn nu := by sorry

end BulkSpectralGap
