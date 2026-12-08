-- Prove2me | Theorems.hex_3b.hex_7d.Thm_SteeringCondExp_proposition_20
-- name    : SteeringCondExp.proposition_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:20.069735+00:00
-- url     : https://prove2.me/theorems/3b7d4fa1-e5e6-53a3-8b1a-31ba7b4dfa79
-- title:
--   Proposition 20 — two-way steering relative to two states ⇔ finite Jones–Kosaki–Longo index
-- statement:
--   Let $A,B\subset B(H)$ be commuting factors with $A\vee B=B(H)$. Equivalent:
--   (a) $[B':A]<\infty$;
--   (b) $B$ can steer $A$ relative to a state vector $\Psi$ and $A$ can steer $B$ relative to a state vector $\Phi$;
--   (c) $B$ can steer $A$ relative to a normal state $\psi$ on $B(H)$ and $A$ can steer $B$ relative to a normal state $\phi$ on $B(H)$.
--   If the equivalent conditions hold, one can have $\Psi=\Phi$ if and only if $A=B'$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: ensemble {ω_x} (finite or countably infinite index set) with Σ_x ω_x = ω → family over any countable type ι : Type with unconditional pointwise sums (HasSum) on the algebra; reason: for positive normal functionals pointwise and predual-norm convergence of the sum agree
--   - encoding: POVM Σ_x b_x = 1 → unconditional sum in the strong operator topology (Σ_x b_x v = v for all v); reason: for positive operators the paper’s sum is the strong limit of the partial sums
--   - encoding: A ∨ B = B(H) → A′ ∩ B′ = ℂ1 (GeneratesAll); reason: double commutant theorem: (A ∪ B)″ = B(H) iff (A ∪ B)′ = ℂ1
--   - encoding: state vector Ω and ω_Ω = ⟨Ω, · Ω⟩ → vecState Ω a = ⟪Ω, a Ω⟫_ℂ with ‖Ω‖ = 1; reason: Mathlib’s inner product is conjugate linear in the first slot, as the paper’s ⟨·,·⟩
--   - reading: [B′ : A] < ∞, the Jones–Kosaki–Longo index of A ⊂ B′ → some faithful normal conditional expectation E : B′ → A with E − λ·id completely positive on B′ for some λ > 0 (HasFiniteIndex); reason: Kosaki’s Ind E = E⁻¹(1) needs operator-valued weights absent from Mathlib; Ind E < ∞ iff E ≥ λ·id in the cp order (Pimsner–Popa; Baillet–Denizeau–Havet 1988), and [B′ : A] = min_E Ind E; this is not Haagerup’s criterion used in the proof
--   - reading: "we can have Ψ = Φ if and only if A = B′" → under (a): (∃ state vector Ψ relative to which B steers A and A steers B) ↔ A = B′; reason: the sentence asks whether one vector can serve both directions
--   - encoding: factors and their inclusions act on a Hilbert space H (a factor has centre ℂ1 ≅ ℂ, so 1 ≠ 0) → [Nontrivial H]; reason: IsFactor/IsIrreducibleSubfactor as defined also hold on the zero space H = 0, where no state vector exists and the statement is false; Nontrivial H excludes only that degenerate case, which the paper's factors (nonzero by definition) never cover
-- source:
--   arXiv:2608.10783v1, Proposition 20, p. 19 (PDF page 19)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators
import Definitions.hex_da.hex_ae.Def_SteeringCondExp_Tensor

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Proposition 20 (arXiv:2608.10783v1, p. 19; = Theorem C (1)): let `A, B ⊂ B(H)` be commuting
factors with `A ∨ B = B(H)`. Equivalent:
(a) `[B′ : A] < ∞`;
(b) `B` can steer `A` relative to a state vector `Ψ` and `A` can steer `B` relative to a state
    vector `Φ`;
(c) `B` can steer `A` relative to a normal state `ψ` on `B(H)` and `A` can steer `B` relative to a
    normal state `ϕ` on `B(H)`.
If the equivalent conditions hold, one can have `Ψ = Φ` iff `A = B′`. -/
theorem proposition_20 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    (A B : VonNeumannAlgebra H) (hAB : A ≤ B.commutant) (hA : IsFactor A) (hB : IsFactor B)
    (hgen : GeneratesAll A B) :
    List.TFAE
      [HasFiniteIndex A B.commutant,
       ∃ Ψ Φ : H, ‖Ψ‖ = 1 ∧ ‖Φ‖ = 1 ∧
         CanSteer (B : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 (vecState Ψ) ∧
         CanSteer (A : Set (H →L[ℂ] H)) (B : Set (H →L[ℂ] H)) 1 (vecState Φ),
       ∃ ψ ϕ : (H →L[ℂ] H) → ℂ, IsNormalStateOn Set.univ 1 ψ ∧ IsNormalStateOn Set.univ 1 ϕ ∧
         CanSteer (B : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 ψ ∧
         CanSteer (A : Set (H →L[ℂ] H)) (B : Set (H →L[ℂ] H)) 1 ϕ] ∧
    (HasFiniteIndex A B.commutant →
      ((∃ Ψ : H, ‖Ψ‖ = 1 ∧
          CanSteer (B : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 (vecState Ψ) ∧
          CanSteer (A : Set (H →L[ℂ] H)) (B : Set (H →L[ℂ] H)) 1 (vecState Ψ)) ↔
        A = B.commutant)) := by sorry

end SteeringCondExp
