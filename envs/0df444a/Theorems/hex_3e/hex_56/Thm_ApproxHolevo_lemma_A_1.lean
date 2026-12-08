-- Prove2me | Theorems.hex_3e.hex_56.Thm_ApproxHolevo_lemma_A_1
-- name    : ApproxHolevo.lemma_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:59.333481+00:00
-- url     : https://prove2.me/theorems/3e566099-ba42-5cd3-965a-c923cfb01757
-- title:
--   Lemma A.1: the Haar $(U\otimes\bar U)$-twirl of a Hermitian $T$ is $\frac{t-f}{d^2-1}1+\frac{d^2f-t}{d^2-1}\Phi$
-- statement:
--   Let $H\cong H'$ with $d=\dim H\ge2$ and let $T\in B(H'\otimes H)$ be Hermitian. Then
--   $$\int_U(U\otimes\bar U)T(U\otimes\bar U)^\dagger\,d\mu(U)=\frac{t-f}{d^2-1}1_{H'\otimes H}+\frac{d^2f-t}{d^2-1}\Phi,$$
--   where $\mu$ is the Haar measure on $U(H)$, $\bar U$ is the entrywise complex conjugate (in the basis defining $\Phi$), $t=\operatorname{Tr}T$, $\Phi$ is the maximally entangled state and $f=\langle\Phi|T|\Phi\rangle=\operatorname{Tr}(T\Phi)$.
--
--   Differences from the source:
--   - encoding: d = dim H (any) → d ≥ 2; reason: the formula divides by d² − 1; the condition only excludes the undefined case d = 1
--   - encoding: the Haar measure dμ(U) on U(H_A) → any probability measure on the matrices that is carried by the unitary group and invariant under left multiplication by unitaries; matrix integrals entrywise; reason: such a measure exists and is unique (the Haar measure)
--   - encoding: H′ ⊗ H, Ū and Φ in an unspecified basis → index set A × A, Ū the entrywise conjugate and |Φ⟩ = d^{-1/2} Σ_i |i⟩|i⟩ in the standard basis; f = Tr(TΦ); reason: Ū and Φ must refer to the same basis (Appendix A); ⟨Φ|T|Φ⟩ = Tr(TΦ)
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Lemma A.1, p. 17

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_d0.hex_32.Def_ApproxHolevo_Covariance

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Lemma A.1** ([67]), arXiv:1709.01111v3, p. 17. Let `H ≅ H'` with `d = dim H ≥ 2` and let
`T ∈ B(H' ⊗ H)` be Hermitian. Then
`∫ (U ⊗ Ū) T (U ⊗ Ū)† dμ(U) = (t − f)/(d² − 1) · 1 + (d² f − t)/(d² − 1) · Φ`,
with `μ` the Haar measure on `U(H)`, `Ū` the entrywise conjugate (in the basis defining `Φ`),
`Φ` the maximally entangled state, `t = Tr T` and `f = ⟨Φ|T|Φ⟩ = Tr(TΦ)`. -/
theorem lemma_A_1 {A : Type} [Fintype A] [DecidableEq A] (hd : 2 ≤ Fintype.card A)
    (μ : Measure (A → A → ℂ)) (hμ : IsHaarUnitary μ)
    (T : Matrix (A × A) (A × A) ℂ) (hT : T.IsHermitian) :
    haarAvg μ (fun U => Matrix.kroneckerMap (· * ·) U (U.map star) * T *
        (Matrix.kroneckerMap (· * ·) U (U.map star))ᴴ) =
      ((T.trace - (T * maxEnt A).trace) / ((Fintype.card A : ℂ) ^ 2 - 1)) •
          (1 : Matrix (A × A) (A × A) ℂ) +
        (((Fintype.card A : ℂ) ^ 2 * (T * maxEnt A).trace - T.trace) /
          ((Fintype.card A : ℂ) ^ 2 - 1)) • maxEnt A := by sorry

end ApproxHolevo
