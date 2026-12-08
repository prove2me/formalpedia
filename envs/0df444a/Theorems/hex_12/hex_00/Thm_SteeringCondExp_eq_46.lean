-- Prove2me | Theorems.hex_12.hex_00.Thm_SteeringCondExp_eq_46
-- name    : SteeringCondExp.eq_46
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:10.754831+00:00
-- url     : https://prove2.me/theorems/1200b6dd-89b6-5e63-9f4c-64b5534c1891
-- title:
--   Eq. (46) — support of an $E$-invariant state: $\operatorname{supp}(\omega_N\circ E)=\operatorname{supp}\omega_N\cdot\operatorname{supp}E$
-- statement:
--   Let $E:M\to N$ be a normal conditional expectation between von Neumann algebras and $\omega_N$ a normal state on $N$. Then
--   $$\operatorname{supp}(\omega_N\circ E)=\operatorname{supp}(\omega_N)\cdot\operatorname{supp}E, \tag{46}$$
--   where $\operatorname{supp}E$ is the smallest projection $e\in M$ with $E(1-e)=0$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: normal (ultraweakly continuous) positive map / conditional expectation → positive linear map E on the domain set with φ ∘ E normal for every normal positive φ on the range (IsNormalCondExp); reason: for positive maps this is equivalent to ultraweak continuity; unitality follows from E|_N = id
--   - encoding: functionals and maps defined on a von Neumann algebra → functions on B(H) whose values are constrained only on the algebra; reason: only the values on the algebra enter every clause; no instance changes
--   - encoding: supp φ, the smallest projection p in the algebra with φ(p) = 1 → 1 − sup{q ∈ algebra projection : φ(q) = 0}, i.e. the projection onto the orthogonal complement of the span of the ranges of those q (supp); reason: equal for normal positive functionals on a von Neumann algebra
--   - encoding: supp E, the smallest projection e ∈ M with E(1 − e) = 0 → 1 − sup{q ∈ M projection : E(q) = 0} (suppMap); reason: for a normal positive map the supremum of its null projections is null, so both describe the same projection
-- source:
--   arXiv:2608.10783v1, Eq. (46), p. 18 (PDF page 18)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Eq. (46) (arXiv:2608.10783v1, p. 18): for a normal conditional expectation `E : M → N` of von
Neumann algebras and a normal state `ω_N` on `N`, `supp(ω_N ∘ E) = supp(ω_N) · supp E`, where
`supp E` is the smallest projection `e ∈ M` with `E(1 − e) = 0`. -/
theorem eq_46 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (N M : VonNeumannAlgebra H) (hNM : N ≤ M) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (hE : IsNormalCondExp M N E) (ωN : (H →L[ℂ] H) → ℂ)
    (hωN : IsNormalStateOn (N : Set (H →L[ℂ] H)) 1 ωN) :
    supp (M : Set (H →L[ℂ] H)) (ωN ∘ E) =
      supp (N : Set (H →L[ℂ] H)) ωN * suppMap (M : Set (H →L[ℂ] H)) E := by sorry

end SteeringCondExp
