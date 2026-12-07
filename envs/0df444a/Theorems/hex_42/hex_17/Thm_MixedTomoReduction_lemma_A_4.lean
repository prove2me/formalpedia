-- Prove2me | Theorems.hex_42.hex_17.Thm_MixedTomoReduction_lemma_A_4
-- name    : MixedTomoReduction.lemma_A_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:19.379277+00:00
-- url     : https://prove2.me/theorems/421769bf-2083-5452-9ef3-fd92677d978e
-- title:
--   The adjoint of the purification channel on $|u\rangle\langle u|^{\otimes n}$
-- statement:
--   Let $1\le r\le d$. For every $|u\rangle\in\mathbb C^d\otimes\mathbb C^r$,
--   $$\Phi^{d,r,\dagger}_{\mathrm{Purify}}\big(U^{\otimes2}_{\mathrm{Schur}}\,|u\rangle\langle u|^{\otimes n}\,(U^{\otimes2}_{\mathrm{Schur}})^\dagger\big)=\sum_{\lambda\vdash n,\ \ell(\lambda)\le r}\frac{\dim(\lambda)}{\dim(V^r_\lambda)}\,|\lambda\rangle\langle\lambda|\otimes I_{\dim(\lambda)}\otimes\nu^d_\lambda(\sigma_u),\qquad\sigma_u=\operatorname{tr}_2|u\rangle\langle u|,$$
--   where $\Phi^{d,r,\dagger}_{\mathrm{Purify}}(\varphi)=\sum_{\lambda,S,T}K^\dagger_{\lambda ST}\varphi K_{\lambda ST}$ with the Kraus operators (33).
--
--   It computes the POVM that $\mathrm{Mix}(\mathcal A_{\mathrm{GPS}})$ induces on the input (Proposition A.3).
--
--   Differences from the source:
--   - generalization: one fixed Schur transform U_Schur ([BCH05]) with Young's orthogonal basis on Sp_λ and the Gelfand–Tsetlin basis on V^d_λ → every SchurTransform: any unitary with U P(π)Q_d(M) U† = Σ_λ |λ⟩⟨λ| ⊗ κ_λ(π) ⊗ ν_λ(M) for all π and all M, κ_λ Young's orthogonal representation, any orthonormal basis of each V^d_λ indexed by the SSYTs; reason: the proofs use only Schur–Weyl duality and that κ_λ is real orthogonal; the paper's transform is one SchurTransform
--   - reading: no range for r stated in the lemma → 1 ≤ r ≤ d; reason: the standing range of Theorem 1.1 (r ≤ d, rank-r states need r ≥ 1), under which Sections 3 and A work
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 45, Lemma A.4 (Kraus operators Eq. (33))

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma A.4 (p. 45): `Φ^{d,r,†}_Purify(U^{⊗2}_Schur |u⟩⟨u|^{⊗n} (U^{⊗2}_Schur)†) =
Σ_{λ⊢n, ℓ(λ)≤r} (dim(λ)/dim(V^r_λ)) |λ⟩⟨λ| ⊗ I_{dim(λ)} ⊗ ν^d_λ(σ_u)`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_A_4 (d r n : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d)
    (T₁ : SchurTransform d n) (T₂ : SchurTransform r n) (u : Fin d × Fin r → ℂ) :
    purifySchurAdj (doubleU T₁ T₂ * tensorPower n (pure u) * (doubleU T₁ T₂).conjTranspose) =
      adjPureSchur T₁ r (traceB1 (pure u)) := by sorry

end MixedTomoReduction
