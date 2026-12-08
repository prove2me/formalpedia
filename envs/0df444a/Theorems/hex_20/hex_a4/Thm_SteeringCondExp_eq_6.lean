-- Prove2me | Theorems.hex_20.hex_a4.Thm_SteeringCondExp_eq_6
-- name    : SteeringCondExp.eq_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:36:31.430969+00:00
-- url     : https://prove2.me/theorems/20a4edaa-7ed1-51d5-a211-e4b8673b7d42
-- title:
--   Eq. (6) — a state-preserving conditional expectation compresses to $s_{A'}=[A\Omega]$; cyclic $\Omega$ forces $A=B'$
-- statement:
--   Let $A\subset B'$ (von Neumann algebras on $H$), $\Omega$ a state vector, and $E:B'\to A$ a normal conditional expectation preserving $\omega_{B'}=\langle\Omega,\cdot\,\Omega\rangle|_{B'}$. With $s_{A'}=[A\Omega]$ the cyclic projection of $A$ relative to $\Omega$, which is also the support projection of $\omega_{A'}$,
--   $$E(b')s_{A'}=s_{A'}b's_{A'},\qquad b'\in B'. \tag{6}$$
--   Thus if $\Omega$ is cyclic for $A$ ($s_{A'}=1$), then $E=\mathrm{id}$ and $A=B'$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive map / conditional expectation → positive linear map E on the domain set with φ ∘ E normal for every normal positive φ on the range (IsNormalCondExp); reason: for positive maps this is equivalent to ultraweak continuity; unitality follows from E|_N = id
--   - encoding: functionals and maps defined on a von Neumann algebra → functions on B(H) whose values are constrained only on the algebra; reason: only the values on the algebra enter every clause; no instance changes
--   - encoding: supp φ, the smallest projection p in the algebra with φ(p) = 1 → 1 − sup{q ∈ algebra projection : φ(q) = 0}, i.e. the projection onto the orthogonal complement of the span of the ranges of those q (supp); reason: equal for normal positive functionals on a von Neumann algebra
--   - encoding: state vector Ω and ω_Ω = ⟨Ω, · Ω⟩ → vecState Ω a = ⟪Ω, a Ω⟫_ℂ with ‖Ω‖ = 1; reason: Mathlib’s inner product is conjugate linear in the first slot, as the paper’s ⟨·,·⟩
-- source:
--   arXiv:2608.10783v1, Eq. (6), p. 4 (PDF page 4)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Eq. (6) and footnote 3 (arXiv:2608.10783v1, pp. 4-5): suppose `A ⊂ B′` and `E : B′ → A` is a
normal conditional expectation preserving the marginal `ω_{B′} = ⟨Ω, · Ω⟩|_{B′}` of a state vector
`Ω`. Then `E(b′) s_{A′} = s_{A′} b′ s_{A′}` for `b′ ∈ B′`, where `s_{A′} = [AΩ]` is the cyclic
projection of `A` relative to `Ω`, which is also the support projection of `ω_{A′}`. Thus if `Ω`
is cyclic for `A` (`s_{A′} = 1`), then `E = id` and `A = B′`. -/
theorem eq_6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : VonNeumannAlgebra H) (hAB : A ≤ B.commutant) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (hE : IsNormalCondExp B.commutant A E)
    (hEΩ : ∀ b ∈ B.commutant, vecState Ω (E b) = vecState Ω b) :
    cyclicProj (A : Set (H →L[ℂ] H)) Ω = supp (A.commutant : Set (H →L[ℂ] H)) (vecState Ω) ∧
    (∀ b ∈ B.commutant,
      E b * cyclicProj (A : Set (H →L[ℂ] H)) Ω =
        cyclicProj (A : Set (H →L[ℂ] H)) Ω * b * cyclicProj (A : Set (H →L[ℂ] H)) Ω) ∧
    (cyclicProj (A : Set (H →L[ℂ] H)) Ω = 1 → (∀ b ∈ B.commutant, E b = b) ∧ A = B.commutant) := by sorry

end SteeringCondExp
