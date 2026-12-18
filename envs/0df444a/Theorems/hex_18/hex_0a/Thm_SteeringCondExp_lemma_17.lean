-- Prove2me | Theorems.hex_18.hex_0a.Thm_SteeringCondExp_lemma_17
-- name    : SteeringCondExp.lemma_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:01.398013+00:00
-- url     : https://prove2.me/theorems/180adbe0-30ab-5768-b451-63146edc3207
-- title:
--   Lemma 17 — $B$-steering is invariant under the cut-down by $\operatorname{supp}\omega_B$
-- statement:
--   Let $A,B$ be commuting factors on $H$, $\omega$ a normal state on $B(H)$ and $p=\operatorname{supp}(\omega_B)\in B$. Then $B$ can steer $A$ relative to $\omega$ on $H$ if and only if $pBp$ can steer $Ap$ relative to $\omega$ on $pH$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: ensemble {ω_x} (finite or countably infinite index set) with Σ_x ω_x = ω → family over any countable type ι : Type with unconditional pointwise sums (HasSum) on the algebra; reason: for positive normal functionals pointwise and predual-norm convergence of the sum agree
--   - encoding: POVM Σ_x b_x = 1 → unconditional sum in the strong operator topology (Σ_x b_x v = v for all v); reason: for positive operators the paper’s sum is the strong limit of the partial sums
--   - encoding: supp φ, the smallest projection p in the algebra with φ(p) = 1 → 1 − sup{q ∈ algebra projection : φ(q) = 0}, i.e. the projection onto the orthogonal complement of the span of the ranges of those q (supp); reason: equal for normal positive functionals on a von Neumann algebra
--   - encoding: von Neumann algebras pBp, Ap, pMp, eN, eMe on the subspace pH (eH) → the sets {pxp}, {ap}, {ea} of operators on H with unit p (e); reason: canonical identification of B(pH) with pB(H)p; no instance changes
--   - encoding: "relative to ω on pH" (the compression pωp) → ω evaluated on operators x = pxp; reason: pωp(x) = ω(pxp) = ω(x) for such x
-- source:
--   arXiv:2608.10783v1, Lemma 17, p. 17 (PDF page 17)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Lemma 17 (arXiv:2608.10783v1, p. 17): let `A, B` be commuting factors on `H`, `ω` a normal
state on `B(H)` and `p = supp(ω_B) ∈ B`. Then `B` can steer `A` relative to `ω` on `H` iff
`pBp` can steer `Ap` relative to `ω` on `pH`. (Algebras on `pH` are encoded as operators
`x = pxp` on `H`, with unit `p`.) -/
theorem lemma_17 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : VonNeumannAlgebra H) (hAB : A ≤ B.commutant) (hA : IsFactor A) (hB : IsFactor B)
    (ω : (H →L[ℂ] H) → ℂ) (hω : IsNormalStateOn Set.univ 1 ω) :
    CanSteer (B : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 ω ↔
      CanSteer (cornerSet (supp (B : Set (H →L[ℂ] H)) ω) B)
        (rightCut A (supp (B : Set (H →L[ℂ] H)) ω)) (supp (B : Set (H →L[ℂ] H)) ω) ω := by sorry

end SteeringCondExp
