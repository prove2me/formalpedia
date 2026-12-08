-- Prove2me | Theorems.hex_44.hex_43.Thm_SteeringCondExp_lemma_10
-- name    : SteeringCondExp.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:38.062482+00:00
-- url     : https://prove2.me/theorems/4443fcec-c299-59b8-b8f7-a7dfc99066bb
-- title:
--   Lemma 10 — extending conditional expectations from corners
-- statement:
--   Let $N\subset M$ be von Neumann algebras.
--   (i) If $p\in N$ is a projection with central cover $1$, every normal conditional expectation $E:pMp\to pNp$ extends to a normal conditional expectation $F:M\to N$ ($F|_{pMp}=E$).
--   (ii) If $e\in N'\cap M$ is a projection with central cover $1$ in $N$ (the only central projection $f\in N$ with $f\ge e$ is $1$), every normal conditional expectation $E:eMe\to eN$ extends to a normal conditional expectation $F:M\to N$ with $eF(x)=E(x)$ for $x\in eMe$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive map / conditional expectation → positive linear map E on the domain set with φ ∘ E normal for every normal positive φ on the range (IsNormalCondExp); reason: for positive maps this is equivalent to ultraweak continuity; unitality follows from E|_N = id
--   - encoding: functionals and maps defined on a von Neumann algebra → functions on B(H) whose values are constrained only on the algebra; reason: only the values on the algebra enter every clause; no instance changes
--   - encoding: von Neumann algebras pBp, Ap, pMp, eN, eMe on the subspace pH (eH) → the sets {pxp}, {ap}, {ea} of operators on H with unit p (e); reason: canonical identification of B(pH) with pB(H)p; no instance changes
-- source:
--   arXiv:2608.10783v1, Lemma 10, p. 14 (PDF page 14)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Lemma 10 (arXiv:2608.10783v1, pp. 14-15): let `N ⊂ M` be von Neumann algebras.
(i) If `p ∈ N` is a projection with central cover `1`, every normal conditional expectation
`E : pMp → pNp` extends to a normal conditional expectation `F : M → N`.
(ii) If `e ∈ N′ ∩ M` is a projection with central cover `1` in `N`, every normal conditional
expectation `E : eMe → eN` extends to a normal conditional expectation `F : M → N` in the sense
that `e F(x) = E(x)` for all `x ∈ eMe`. -/
theorem lemma_10 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (N M : VonNeumannAlgebra H) (hNM : N ≤ M) :
    (∀ p : H →L[ℂ] H, p ∈ N → IsStarProjection p → IsCentralCover (N : Set (H →L[ℂ] H)) p 1 →
      ∀ E : (H →L[ℂ] H) → (H →L[ℂ] H),
        IsNormalCondExp (cornerSet p M) (cornerSet p N) E →
        ∃ F : (H →L[ℂ] H) → (H →L[ℂ] H), IsNormalCondExp M N F ∧
          ∀ x ∈ cornerSet p M, F x = E x) ∧
    (∀ e : H →L[ℂ] H, e ∈ N.commutant → e ∈ M → IsStarProjection e →
      IsCentralCover (N : Set (H →L[ℂ] H)) e 1 →
      ∀ E : (H →L[ℂ] H) → (H →L[ℂ] H),
        IsNormalCondExp (cornerSet e M) (leftCut e N) E →
        ∃ F : (H →L[ℂ] H) → (H →L[ℂ] H), IsNormalCondExp M N F ∧
          ∀ x ∈ cornerSet e M, e * F x = E x) := by sorry

end SteeringCondExp
