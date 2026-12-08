-- Prove2me | Theorems.hex_03.hex_d8.Thm_TwoQubitBinegativity_lemma_1
-- name    : TwoQubitBinegativity.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:01.954861+00:00
-- url     : https://prove2.me/theorems/03d8ff63-d1bc-5966-9e0e-f44d5f4741e2
-- title:
--   Lemma 1 — for an entangled state a rank-3 positive part $P$ is in the normal form of Eq. (2), and a lower-rank $P$ is approximated by such
-- statement:
--   Let $\sigma$ be an entangled two-qubit state (a trace-one positive semidefinite operator on $\mathbb C^2\otimes\mathbb C^2$ that is not separable), and write
--   $$\sigma^{T_B}=P-\lambda|\psi\rangle\langle\psi|$$
--   with $P\ge0$, $P|\psi\rangle=0$, $\lambda>0$ and $\langle\psi|\psi\rangle=1$, where $T_B$ is the partial transpose on the second qubit. Then:
--
--   (a) if $\operatorname{rank}P=3$, $P$ is in the normal form of Eq. (2);
--
--   (b) if $\operatorname{rank}P<3$, then for every $\varepsilon>0$ there exist $\sigma'$, with every entry within $\varepsilon$ of the corresponding entry of $\sigma$, and $P'$ such that $\sigma'^{T_B}=P'-\lambda|\psi\rangle\langle\psi|$, $P'|\psi\rangle=0$, $\operatorname{rank}P'=3$ and $P'$ is in the normal form of Eq. (2).
--
--   The normal form of Eq. (2) is $P=\frac1N\sum_{i=0}^3p_i(A\otimes B)|e_i\rangle\langle e_i|(A^\dagger\otimes B^\dagger)$ with $N>0$, $p_i\ge0$, $\sum p_i=1$, $p_0$ largest, $p_3$ smallest, $\det A=\det B=1$ and $(|e_i\rangle)=(|\psi^-\rangle,|\psi^+\rangle,|\phi^-\rangle,|\phi^+\rangle)$.
--
--   Differences from the source:
--   - reading: σ′ in the vicinity of σ → for every ε > 0 some σ′ with every entry within ε of σ; reason: 'vicinity' is not quantified in the paper; the proof takes P′ = P + ε|ψ⊥⟩⟨ψ⊥| with ε infinitesimally small, i.e. arbitrarily close; all norms on 4×4 matrices are equivalent
--   - reading: λ and |ψ⟩ in σ^{T_B} = P − λ|ψ⟩⟨ψ| → λ > 0 and ⟨ψ|ψ⟩ = 1 as hypotheses; reason: Eq. (4) introduces λ as minus the negative eigenvalue and |ψ⟩ as the normalized eigenstate, which the lemma's 'write down as' refers to
-- source:
--   S. Ishizaka, Binegativity and geometry of entangled states in two qubits, arXiv:quant-ph/0308056v3, Lemma 1, p. 2

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability
import Definitions.hex_46.hex_5b.Def_QAlgorithms_Papers_Independent_Dependency50_P32
import Definitions.hex_80.hex_57.Def_TwoQubitBinegativity_NormalForm

open QAlgorithms (IsDensityMatrix)
open QAlgorithms.Entanglement (IsSeparableDensity)
open QAlgorithms.Papers.Independent.Dependency50.P32 (partialTranspose)

open scoped Matrix ComplexOrder

namespace TwoQubitBinegativity

/-- **Lemma 1** (arXiv:quant-ph/0308056v3, p. 2). Let `σ` be an entangled two-qubit state
(trace-one positive semidefinite on `ℂ² ⊗ ℂ²`, not separable) and write
`σ^{T_B} = P − λ|ψ⟩⟨ψ|` (Eq. (4)) with `P ≥ 0`, `P|ψ⟩ = 0`, `λ > 0` and `ψ` a unit vector.
(a) If `P` has rank `3`, then `P` is in the normal form of Eq. (2).
(b) If `P` has rank less than `3`, then for every `ε > 0` there are `σ'` (entrywise within
`ε` of `σ`) and `P'` with `σ'^{T_B} = P' − λ|ψ⟩⟨ψ|` (same `λ` and `ψ`), `P'|ψ⟩ = 0`,
`rank P' = 3` and `P'` in the normal form of Eq. (2). -/
theorem lemma_1 (σ P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (lam : ℝ)
    (ψ : Fin 2 × Fin 2 → ℂ)
    (hσ : IsDensityMatrix σ) (hent : ¬ IsSeparableDensity σ)
    (hP : P.PosSemidef) (hlam : 0 < lam) (hψ : star ψ ⬝ᵥ ψ = 1) (hPψ : P *ᵥ ψ = 0)
    (hdec : partialTranspose σ = P - ((lam : ℝ) : ℂ) • Matrix.vecMulVec ψ (star ψ)) :
    (P.rank = 3 → IsNormalForm2 P) ∧
    (P.rank < 3 → ∀ ε : ℝ, 0 < ε →
      ∃ σ' P' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        (∀ i j, ‖σ' i j - σ i j‖ < ε) ∧
        partialTranspose σ' = P' - ((lam : ℝ) : ℂ) • Matrix.vecMulVec ψ (star ψ) ∧
        P' *ᵥ ψ = 0 ∧ P'.rank = 3 ∧ IsNormalForm2 P') := by sorry

end TwoQubitBinegativity
