-- Prove2me | Theorems.hex_32.hex_ca.Thm_DepolGaussian_proposition_II_8
-- name    : DepolGaussian.proposition_II_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:38.044008+00:00
-- url     : https://prove2.me/theorems/32cabc1e-2643-5ab5-8744-db398c276690
-- title:
--   Proposition II.8: $\Phi^\eta_{M\to N}=\Theta_{N,\eta}\circ L_{M\to N}$
-- statement:
--   For $0\le\eta\le1$ and every sector $N$ of $M$ with $p_N>0$,
--   $$\Phi^\eta_{M\to N}=\Theta_{N,\eta}\circ L_{M\to N},\qquad\Theta_{N,\eta}(X)=\frac1{q_N}P_N\mathcal D_\eta^{\otimes N}(X)P_N\ \ (X\in L(\mathrm{Sym}^N(\mathbb C^2))).$$
--
--   Differences from the source:
--   - encoding: operators on Sym^n(C²) ⊂ (C²)^{⊗n} → matrices in the Dicke basis |D^n_0⟩,…,|D^n_n⟩ (Fin (n+1)), lifted to (C²)^{⊗n} by V X V† (symLift); reason: V : |k⟩ ↦ |D^n_k⟩ is an isometry onto Sym^n(C²); same operators
--   - encoding: Φ^η_{M→N} defined through the Schur–Weyl block of (7) via an unspecified identification Q_{M,N} ≅ Sym^N(C²) → condChannel: Φ^η_{M→N}(X) = (m_{M,N}/p_N) J_N† D_η^{⊗M}(X) J_N with the equivariant copy J_N φ = φ ⊗ |Ψ⁻⟩^{⊗(M−N)/2} of Q_{M,N}; reason: J_N is GL(2)-equivariant (g^{⊗M}J_N = det(g)^{(M−N)/2} J_N S_N(g)), so by Schur's lemma this is the normalized block of (7) for every equivariant identification; Theorem 1 asserts the block decomposition with it
--   - reading: Θ_{N,η} defined for X ∈ L(Q_{M,N}) (Eq. (II.11)) → theta η N acts on L(Sym^N(C²)); reason: Q_{M,N} ≅ Sym^N(C²) = Q_{N,N}, and (II.12) composes Θ_{N,η} with L_{M→N}, whose output is L(Sym^N(C²))
--   - encoding: 'For 0 ≤ η ≤ 1' with Φ^η_{M→N} = Ψ^η_{M→N}/p_N defined 'whenever p_N > 0' (p. 13) → 0 ≤ η ≤ 1 and 0 < pN η M N; reason: excludes only blocks on which Φ is undefined (η = 1, N < M)
-- source:
--   arXiv:2609.39747v3, Proposition II.8, p. 14

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

namespace DepolGaussian

/-- Proposition II.8 (arXiv:2609.39747v3, p. 14). For `0 ≤ η ≤ 1` and every sector `N` of `M`
with `p_N > 0`, `Φ^η_{M→N} = Θ_{N,η} ∘ L_{M→N}`, where
`Θ_{N,η}(X) = q_N^{−1} P_N D_η^{⊗N}(X) P_N` on `L(Sym^N(ℂ²))` (Eq. (II.11)). -/
theorem proposition_II_8 (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (hpar : N % 2 = M % 2) (hp : 0 < pN η M N) :
    ∀ X : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ,
      condChannel η M N X = theta η N (loss M N X) := by sorry

end DepolGaussian
