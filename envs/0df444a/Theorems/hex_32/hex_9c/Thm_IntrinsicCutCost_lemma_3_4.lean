-- Prove2me | Theorems.hex_32.hex_9c.Thm_IntrinsicCutCost_lemma_3_4
-- name    : IntrinsicCutCost.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:10.512576+00:00
-- url     : https://prove2.me/theorems/329ce1ea-27f3-51a4-b29e-8ed062bed15d
-- title:
--   Lemma 3.4: flat Schmidt spectrum of a syndrome projector
-- statement:
--   Let $P_1,\dots,P_r$ be independent commuting signed Pauli generators with binary space $S$, let $\Pi_s$ be any syndrome projector, and let $|\hat\Pi_s\rangle=|\Pi_s\rangle\!\rangle/\sqrt{\operatorname{Tr}\Pi_s}$ be its normalized vectorization on the data $Q$ and a reference copy $Q'$. Across the cut $(U,U')\,|\,(U^c,(U^c)')$ this vector has exactly $2^{\chi_U(S)}$ nonzero Schmidt coefficients, all equal to $2^{-\chi_U(S)/2}$. Equivalently, if $M$ is the vector reshaped across the cut and $R=MM^\dagger$ its reduced operator,
--
--   $$
--   R^2=2^{-\chi_U(S)}R,\qquad\operatorname{rank}R=2^{\chi_U(S)},\qquad S(R)=\chi_U(S)\ \text{bits}.
--   $$
--
--   So the Schmidt rank is $2^{\chi_U(S)}$ and the entanglement entropy is $\chi_U(S)$ bits, for every syndrome and every cut, with no correctability assumption.
--
--   This is the target state that every nonzero branch of an exact circuit must produce on the reference input, which drives Theorem 3.5 and Corollary 3.9.
--
--   **Formalization Note** The Schmidt coefficients are the singular values of $M$; "exactly $2^\chi$ nonzero coefficients, all equal to $2^{-\chi/2}$" is equivalent to the stated identities for $R=MM^\dagger$ (its nonzero eigenvalues are the squared coefficients).
--
--   Differences from the source:
--   - encoding: 2^χ nonzero Schmidt coefficients all equal to 2^{-χ/2} → R² = 2^{-χ} R and rank R = 2^χ for R = M M†; reason: the squared Schmidt coefficients are the nonzero eigenvalues of R; the two formulations are equivalent
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Lemma 3.4, p. 15; Appendix A.3, eqs. (A.11)-(A.15), pp. 35-36

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer

namespace IntrinsicCutCost

open Matrix

/-- Lemma 3.4 (arXiv:2609.39705v2, p. 15): for every syndrome `s` and every cut `U`, the
normalized vectorized projector `|Π̂_s⟩ = |Π_s⟩⟩/√(Tr Π_s)` has, across
`(U, U′) | (Uᶜ, (Uᶜ)′)`, exactly `2^{χ_U(S)}` nonzero Schmidt coefficients, all equal to
`2^{−χ_U(S)/2}`; equivalently its reduced operator `R = M M†` (`M` the vector reshaped across
the cut) satisfies `R² = 2^{−χ} R` and `rank R = 2^χ`.  Its entanglement entropy is `χ_U(S)`
bits. -/
theorem lemma_3_4 {D : Type} [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (s : Fin C.r → ZMod 2)
    (U : Finset D) :
    let v : ((D → Fin 2) × (D → Fin 2)) → ℂ := fun p =>
      ((Real.sqrt (C.proj s).trace.re : ℝ) : ℂ)⁻¹ * vecOp (C.proj s) p
    let M := cutMatrix U v
    let R := M * Mᴴ
    R * R = ((2 : ℂ) ^ chi C.space (U : Set D))⁻¹ • R ∧
      R.rank = 2 ^ chi C.space (U : Set D) ∧
      vnEntropy R = (chi C.space (U : Set D) : ℝ) := by sorry

end IntrinsicCutCost
