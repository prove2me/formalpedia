-- Prove2me | Theorems.hex_38.hex_a6.Thm_MixedTomoReduction_lemma_3_4
-- name    : MixedTomoReduction.lemma_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:23.076105+00:00
-- url     : https://prove2.me/theorems/38a6dc7d-caef-5fbd-be27-9dd21e898e99
-- title:
--   Random purification formula in the Schur basis
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a mixed state and let $|\rho_0\rangle\in\mathbb C^d\otimes\mathbb C^r$ be a fixed purification of $\rho$ ($\operatorname{tr}_B|\rho_0\rangle\langle\rho_0|=\rho$). A random purification is $|\rho\rangle=(I_d\otimes U)|\rho_0\rangle$ with $U$ Haar-distributed on $U(r)$. Then
--   $$U^{\otimes2}_{\mathrm{Schur}}\Big(\mathop{\mathbf E}_{|\rho\rangle}|\rho\rangle\langle\rho|^{\otimes n}\Big)(U^{\dagger}_{\mathrm{Schur}})^{\otimes2}=\sum_{\lambda\vdash n,\ \ell(\lambda)\le r}\dim(\lambda)\,|\lambda\lambda\rangle\langle\lambda\lambda|_{YY'}\otimes|\mathrm{EPR}_\lambda\rangle\langle\mathrm{EPR}_\lambda|_{PP'}\otimes\nu^d_\lambda(\rho)_Q\otimes\Big(\frac{I_{\dim(V^r_\lambda)}}{\dim(V^r_\lambda)}\Big)_{Q'}.$$
--
--   This identifies the target of the random purification channel block by block, which is how Theorem 1.1 is proved.
--
--   Differences from the source:
--   - generalization: one fixed Schur transform U_Schur ([BCH05]) with Young's orthogonal basis on Sp_λ and the Gelfand–Tsetlin basis on V^d_λ → every SchurTransform: any unitary with U P(π)Q_d(M) U† = Σ_λ |λ⟩⟨λ| ⊗ κ_λ(π) ⊗ ν_λ(M) for all π and all M, κ_λ Young's orthogonal representation, any orthonormal basis of each V^d_λ indexed by the SSYTs; reason: the proofs use only Schur–Weyl duality and that κ_λ is real orthogonal; the paper's transform is one SchurTransform
--   - reading: no range for r stated in the lemma → 1 ≤ r ≤ d; reason: the standing range of Theorem 1.1 (r ≤ d, rank-r states need r ≥ 1), under which Sections 3 and A work
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 21, Lemma 3.4

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 3.4 (p. 21): the Haar-averaged random purification in the double Schur basis.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_3_4 (d r n : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d)
    (T₁ : SchurTransform d n) (T₂ : SchurTransform r n)
    (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (ρ₀ : Fin d × Fin r → ℂ) (hpur : traceB1 (pure ρ₀) = ρ) :
    doubleU T₁ T₂ *
        opIntegral (haarU (Fin r)) (fun U =>
          tensorPower n (auxAction (d := d) U * pure ρ₀ * (auxAction (d := d) U)ᴴ)) *
        (doubleU T₁ T₂).conjTranspose =
      randPurSchur T₁ r ρ := by sorry

end MixedTomoReduction
