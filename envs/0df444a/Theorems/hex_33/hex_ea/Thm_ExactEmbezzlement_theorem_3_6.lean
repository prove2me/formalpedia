-- Prove2me | Theorems.hex_33.hex_ea.Thm_ExactEmbezzlement_theorem_3_6
-- name    : ExactEmbezzlement.theorem_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:14.620407+00:00
-- url     : https://prove2.me/theorems/33eadc4a-71ed-5f05-a0b4-3bd9f95a0caa
-- title:
--   Theorem 3.6 — self-testing of monopartite exact embezzlement
-- statement:
--   For $a=1,2$ let $(R_a,\psi_a)$ be a monopartite exact embezzlement protocol for $\varphi$ in $(M_a,H_a)$, $N_a=W^*(\{R_{a,i0}\})$, $P_a$, $P_a'$ the support projections of the marginals of $\psi_a$ on $N_a$ and $N_a'$, $Q_a=P_aP_a'$ and $V_{a,i}=Q_aR_{a,i0}^*Q_a$. Then there is a unitary $U:Q_1H_1\to Q_2H_2$ with $U\psi_1=\psi_2$, $UV_{1,i}U^*=V_{2,i}$ for all $i$, and
--   $$U(Q_1N_1Q_1)U^*=Q_2N_2Q_2 .$$
--
--   Differences from the source:
--   - encoding: the vector ψ regarded as an element of the compressed space → the orthogonal projection of ψ onto that subspace (`toSub`); reason: the support projections fix ψ (p. 8), so this is ψ itself
--   - encoding: Q_a = P_aP_a′ and Q_aH_a → the closed subspace P_aH_a ∩ P_a′H_a (`qSubspace` of N_a); reason: P_a ∈ N_a and P_a′ ∈ N_a′ commute
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Theorem 3.6, p. 21 (PDF page 21)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Theorem 3.6 (arXiv:2605.22713v2, p. 21): self-testing of monopartite exact embezzlement.
For `a = 1, 2` let `(R_a, ψ_a)` exactly embezzle `φ` in `(M_a, H_a)`, `N_a = W^*({R_{a,i0}})`,
`Q_a = P_a P_a'` (support projections of the marginals of `ψ_a` on `N_a` and `N_a'`),
`V_{a,i} = Q_a R_{a,i0}^* Q_a`. Then a unitary `U : Q_1 H_1 → Q_2 H_2` satisfies `Uψ_1 = ψ_2`,
`U V_{1,i} U^* = V_{2,i}` for all `i`, and `U(Q_1 N_1 Q_1)U^* = Q_2 N_2 Q_2`. -/
theorem theorem_3_6 {d : ℕ} (φ : SchmidtState d) {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (M₁ : VonNeumannAlgebra H₁) (R₁ : BlockMat d H₁) (ψ₁ : H₁)
    (M₂ : VonNeumannAlgebra H₂) (R₂ : BlockMat d H₂) (ψ₂ : H₂)
    (h₁ : IsMonopartite M₁ φ R₁ ψ₁) (h₂ : IsMonopartite M₂ φ R₂ ψ₂) :
    ∃ U : qSubspace (colAlg φ R₁) ψ₁ ≃ₗᵢ[ℂ] qSubspace (colAlg φ R₂) ψ₂,
      U (toSub (qSubspace (colAlg φ R₁) ψ₁) ψ₁) = toSub (qSubspace (colAlg φ R₂) ψ₂) ψ₂ ∧
      (∀ i, conjBy U (compress (qSubspace (colAlg φ R₁) ψ₁) (star (R₁ i φ.zero))) =
        compress (qSubspace (colAlg φ R₂) ψ₂) (star (R₂ i φ.zero))) ∧
      conjBy U '' compressSet (qSubspace (colAlg φ R₁) ψ₁) (colAlg φ R₁) =
        compressSet (qSubspace (colAlg φ R₂) ψ₂) (colAlg φ R₂) := by sorry

end ExactEmbezzlement
