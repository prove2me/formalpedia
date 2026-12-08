-- Prove2me | Theorems.hex_27.hex_36.Thm_CovariantLearning_theorem_26
-- name    : CovariantLearning.theorem_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:02:36.047072+00:00
-- url     : https://prove2.me/theorems/27361c74-2acd-5f7f-a186-975c8e2bb1e9
-- title:
--   Theorem 26 — λ_max(E_n) = 1 − C_G/n + O(n^{−4/3})
-- statement:
--   **Theorem 26** (largest eigenvalue of the estimation matrix), arXiv:2609.39280v1, p. 70. For a fixed compact `G` and continuous unitary representations `U₁`, `U₂` with `d₁ ≥ 1`, `W_G ≠ ∅`, `λ_max(E_n) = 1 - C_G/n + O(n^{-4/3})`, `C_G = d_I⁻¹(Σ_λ m_λ √(d_λ(M_λ - m_λ)))²`; the constant in `O` may depend on `(G, U₁, U₂)`.
--
--   Differences from the source:
--   - reading: a compact group G and a (finite-dimensional) unitary representation, decomposed by Peter–Weyl and integrated with Haar measure → a compact topological group and a continuous homomorphism U : G →* U(ℂ^ι); reason: Peter–Weyl and the Haar integrals the paper uses presuppose continuity; finite groups carry the discrete topology and are included
--   - encoding: the isotypic data d_λ, m_λ (and M_λ) of the representations → quantified over every isotypic decomposition (a unitary T with T U(g) T† = ⊕_λ U_λ(g) ⊗ 1, U_λ irreducible and pairwise inequivalent; common labels for the two representations); reason: dimensions and multiplicities do not depend on the chosen decomposition; labels with m_λ = 0 contribute 0 to every sum, as in the paper's convention
--   - reading: the Haar measure on W_G and √(M_λ − m_λ) (implicitly W_G ≠ ∅) → hypothesis W_G ≠ ∅ (equivalently m_λ ≤ M_λ for all λ); reason: the paper's objects are only defined when W_G is nonempty; declared in BRIEF.json
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
--   - reading: a Hilbert space I with d_I = Σ_λ d_λ m_λ (Eq. (125)) appearing as a denominator → hypothesis d₁ = dim I ≥ 1; reason: for I = 0 the normalized Choi states and C_G are undefined (division by d_I = 0); excludes only that degenerate case
-- source:
--   arXiv:2609.39280v1, Theorem 26, p. 70

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_98.hex_bf.Def_CovariantLearning_Appendix

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Theorem 26** (largest eigenvalue of the estimation matrix), arXiv:2609.39280v1, p. 70. For a
fixed compact `G` and continuous unitary representations `U₁`, `U₂` with `d₁ ≥ 1`, `W_G ≠ ∅`,
`λ_max(E_n) = 1 - C_G/n + O(n^{-4/3})`, `C_G = d_I⁻¹(Σ_λ m_λ √(d_λ(M_λ - m_λ)))²`; the constant in
`O` may depend on `(G, U₁, U₂)`. -/
theorem theorem_26 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {d₁ d₂ : ℕ} (U₁ : G →* UMat (Fin d₁))
    (U₂ : G →* UMat (Fin d₂)) (hU₁ : Continuous fun g => rm U₁ g)
    (hU₂ : Continuous fun g => rm U₂ g) (hd₁ : 1 ≤ d₁)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] (dim m M : Λ → ℕ)
    (irr : ∀ l, G → Matrix (Fin (dim l)) (Fin (dim l)) ℂ)
    (T₁ : Matrix (IsoIdx Λ dim m) (Fin d₁) ℂ) (T₂ : Matrix (IsoIdx Λ dim M) (Fin d₂) ℂ)
    (hT₁ : IsIsoDecomp (rm U₁) Λ dim m irr T₁) (hT₂ : IsIsoDecomp (rm U₂) Λ dim M irr T₂)
    (hW : (covIso (rm U₁) (rm U₂)).Nonempty) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |lamMax (estMatrix dim m M n) - (1 - parC dim m M / n)| ≤ C * (n : ℝ) ^ (-(4 / 3 : ℝ)) := by sorry

end CovariantLearning
