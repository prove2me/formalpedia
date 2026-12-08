-- Prove2me | Theorems.hex_3a.hex_be.Thm_SteeringCondExp_remark_13
-- name    : SteeringCondExp.remark_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:36:24.608091+00:00
-- url     : https://prove2.me/theorems/3abe0cc1-acf7-50ae-899d-e6527277c54d
-- title:
--   Remark 13 — binary ensembles suffice in Theorem 9
-- statement:
--   In the setting of Theorem 9 ($A,B$ commuting factors, $\Omega$ a state vector): if every two-element ensemble on $A$ with average $\omega_A$ extends to an ensemble on $B'$ with average $\omega_{B'}$, then there is an $\Omega$-preserving normal conditional expectation $E:B'\to A$, so the equivalent conditions of Theorem 9 hold. By Corollary 8 this is the same as: it is enough that $B$ can steer all binary ensembles (p. 4).
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: normal (ultraweakly continuous) positive map / conditional expectation → positive linear map E on the domain set with φ ∘ E normal for every normal positive φ on the range (IsNormalCondExp); reason: for positive maps this is equivalent to ultraweak continuity; unitality follows from E|_N = id
--   - encoding: ensemble {ω_x} (finite or countably infinite index set) with Σ_x ω_x = ω → family over any countable type ι : Type with unconditional pointwise sums (HasSum) on the algebra; reason: for positive normal functionals pointwise and predual-norm convergence of the sum agree
--   - encoding: state vector Ω and ω_Ω = ⟨Ω, · Ω⟩ → vecState Ω a = ⟪Ω, a Ω⟫_ℂ with ‖Ω‖ = 1; reason: Mathlib’s inner product is conjugate linear in the first slot, as the paper’s ⟨·,·⟩
--   - encoding: functionals and maps defined on a von Neumann algebra → functions on B(H) whose values are constrained only on the algebra; reason: only the values on the algebra enter every clause; no instance changes
--   - reading: "item (b) of Theorem B may be weakened to only the case of binary ensembles" → the binary extension property (index Fin 2) implies (c) of Theorem 9; reason: the remark says (b) restricted to binary ensembles still implies the equivalent conditions; (c) is one of them
-- source:
--   arXiv:2608.10783v1, Remark 13, p. 16 (PDF page 16)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Remark 13 (arXiv:2608.10783v1, p. 16; announced on p. 4): in Theorem 9, item (b) may be
weakened to binary ensembles. For commuting factors `A, B ⊂ B(H)` and a state vector `Ω`: if every
two-element ensemble on `A` with average `ω_A` extends to an ensemble on `B′` with average
`ω_{B′}`, then there is an `Ω`-preserving normal conditional expectation `E : B′ → A` (so the
equivalent conditions (a)-(c) of Theorem 9 hold). -/
theorem remark_13 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : VonNeumannAlgebra H) (hAB : A ≤ B.commutant) (hA : IsFactor A) (hB : IsFactor B)
    (Ω : H) (hΩ : ‖Ω‖ = 1)
    (hbin : ∀ ωA : Fin 2 → (H →L[ℂ] H) → ℂ,
      IsEnsembleOn (A : Set (H →L[ℂ] H)) ωA (vecState Ω) →
      ∃ ωB : Fin 2 → (H →L[ℂ] H) → ℂ,
        IsEnsembleOn (B.commutant : Set (H →L[ℂ] H)) ωB (vecState Ω) ∧
          ∀ x, ∀ a ∈ A, ωB x a = ωA x a) :
    ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H), IsNormalCondExp B.commutant A E ∧
      ∀ b ∈ B.commutant, vecState Ω (E b) = vecState Ω b := by sorry

end SteeringCondExp
