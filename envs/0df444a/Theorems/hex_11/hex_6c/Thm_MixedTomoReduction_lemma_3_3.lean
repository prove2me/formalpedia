-- Prove2me | Theorems.hex_11.hex_6c.Thm_MixedTomoReduction_lemma_3_3
-- name    : MixedTomoReduction.lemma_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:23.465683+00:00
-- url     : https://prove2.me/theorems/116c3909-ad7e-5ae0-b214-97e1f72485fe
-- title:
--   Formula for $|u\rangle\langle u|^{\otimes n}$ in the double Schur basis
-- statement:
--   Let $|u\rangle\in\mathbb C^d\otimes\mathbb C^r$. Then there are (unnormalized) vectors $|u_{\lambda\lambda}\rangle_{QQ'}\in V^d_\lambda\otimes V^r_\lambda$ such that
--   $$U^{\otimes2}_{\mathrm{Schur}}\cdot|u\rangle\langle u|^{\otimes n}\cdot(U^{\otimes2}_{\mathrm{Schur}})^\dagger=\sum_{\substack{\lambda\vdash n,\ \ell(\lambda)\le r\\ \mu\vdash n,\ \ell(\mu)\le r}}|\lambda\lambda\rangle\langle\mu\mu|_{YY'}\otimes|\mathrm{EPR}_\lambda\rangle\langle\mathrm{EPR}_\mu|_{PP'}\otimes|u_{\lambda\lambda}\rangle\langle u_{\mu\mu}|_{QQ'}, \tag{13}$$
--   and, for each $\lambda$ with $\ell(\lambda)\le r$,
--   $$\operatorname{tr}_{Q'}\big(|u_{\lambda\lambda}\rangle\langle u_{\lambda\lambda}|_{QQ'}\big)=\dim(\lambda)\cdot\nu^d_\lambda(\sigma_u)_Q,\qquad\sigma_u=\operatorname{tr}_{B_1}(|u\rangle\langle u|_{A_1B_1}). \tag{14}$$
--
--   Both conclusions are used: (13) for the twirl of Lemma 3.4 and (14) for the reduced states in Lemma A.4.
--
--   **Formalization Note** The family $(|u_{\lambda\lambda}\rangle)_\lambda$ is a function of $\lambda$ and of the two semistandard tableaux indexing $V^d_\lambda\otimes V^r_\lambda$.
--
--   Differences from the source:
--   - generalization: one fixed Schur transform U_Schur ([BCH05]) with Young's orthogonal basis on Sp_λ and the Gelfand–Tsetlin basis on V^d_λ → every SchurTransform: any unitary with U P(π)Q_d(M) U† = Σ_λ |λ⟩⟨λ| ⊗ κ_λ(π) ⊗ ν_λ(M) for all π and all M, κ_λ Young's orthogonal representation, any orthonormal basis of each V^d_λ indexed by the SSYTs; reason: the proofs use only Schur–Weyl duality and that κ_λ is real orthogonal; the paper's transform is one SchurTransform
--   - reading: no range for r stated in the lemma → 1 ≤ r ≤ d; reason: the standing range of Theorem 1.1 (r ≤ d, rank-r states need r ≥ 1), under which Sections 3 and A work
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 20, Lemma 3.3, Eqs. (13)–(14)

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 3.3 (pp. 20–21), Eqs. (13)–(14): `|u⟩⟨u|^{⊗n}` in the double Schur basis.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_3_3 (d r n : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d)
    (T₁ : SchurTransform d n) (T₂ : SchurTransform r n) (u : Fin d × Fin r → ℂ) :
    ∃ uv : YoungDiagram → (ℕ × ℕ → Option (Fin d)) → (ℕ × ℕ → Option (Fin r)) → ℂ,
      doubleU T₁ T₂ * tensorPower n (pure u) * (doubleU T₁ T₂).conjTranspose =
        (fun X Y => eprCoef X.1 X.2 * conj (eprCoef Y.1 Y.2) *
          uv X.1.1.val X.1.2.2.code X.2.2.2.code * conj (uv Y.1.1.val Y.1.2.2.code Y.2.2.2.code)) ∧
      ∀ L : PartIdx n d, L.val ∈ partitions n r →
        (fun T T' : SSYT L.val d =>
          ∑ R : SSYT L.val r, uv L.val T.code R.code * conj (uv L.val T'.code R.code)) =
          (specht n L.val : ℂ) • T₁.ν L (traceB1 (pure u)) := by sorry

end MixedTomoReduction
