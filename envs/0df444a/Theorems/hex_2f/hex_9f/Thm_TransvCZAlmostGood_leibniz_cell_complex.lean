-- Prove2me | Theorems.hex_2f.hex_9f.Thm_TransvCZAlmostGood_leibniz_cell_complex
-- name    : TransvCZAlmostGood.leibniz_cell_complex
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:27.992828+00:00
-- url     : https://prove2.me/theorems/2f9fa024-94f7-5f65-919c-4ad8f7ef9a0b
-- title:
--   Section 3.3 — Leibniz rules for cup and cap products on cell complexes
-- statement:
--   Let $X$ be a finite regular cell complex, $A_\#$ any approximate inverse, $\mathcal F,\mathcal G$ sheaves on $X$ over $\mathbb F_q$ ($q$ a power of $2$), and $\smile,\frown$ the products of Definition 3.13. Then
--   1. for $\alpha\in C^p(X,\mathcal F)$, $\beta\in C^q(X,\mathcal G)$: $$\delta(\alpha\smile\beta)=(\delta\alpha)\smile\beta+\alpha\smile(\delta\beta);$$
--   2. for $\alpha\in C^p(X,\mathcal F)$, $x\in C_{p+q+1}(X,\mathcal F\otimes\mathcal G)$: $$\partial(\alpha\frown x)=(\delta\alpha)\frown x+\alpha\frown(\partial x).$$
--
--   The paper states this as "obvious" right after Definition 3.13; it makes both products descend to (co)homology for every choice of approximate inverse.
--
--   Differences from the source:
--   - generalization: finite regular cell complex (Definition 2.1) → regular cell poset `IsRegularCellPoset`: graded, even diamonds, two vertices per edge, closed cells F2-acyclic; reason: these are the properties of a regular CW face poset the paper uses (pp. 4, 12–14); every face poset of a finite regular cell complex satisfies them, so the Lean statement specializes to the source
--   - encoding: C^p(X,F), C_p(X,F) as separate spaces → one space of all-degree (co)chains with the predicates IsDeg / IsChainDeg; products are indexed by the degrees; reason: same objects; a product is zero off its target degree
--   - encoding: chains identified with cochains through a basis, F^T a transposed matrix → chains are dual vectors and F^T is the dual map; reason: basis-free form of the same identification (p. 6)
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Section 3.3, p. 16 (sentence after Definition 3.13)

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision

namespace TransvCZAlmostGood

/-- Section 3.3, p. 16: the Leibniz rules for the cup and cap products of Definition 3.13 on a finite
regular cell complex, for any approximate inverse. -/
theorem leibniz_cell_complex {X : Type} [PartialOrder X] [Fintype X] [CellPoset X]
    (hX : IsRegularCellPoset X) {K : Type} [Field K] [Fintype K] [CharP K 2]
    (A : (SD X → K) →ₗ[K] (X → K)) (hA : IsApproxInverse A) (F G : PSheaf K X) (p q : ℕ) :
    (∀ (α : Cochain F) (β : Cochain G), IsDeg p α → IsDeg q β →
      coboundary (F.tensor G) (cellCup A p q F G α β) =
        cellCup A (p + 1) q F G (coboundary F α) β + cellCup A p (q + 1) F G α (coboundary G β)) ∧
    ∀ (α : Cochain F) (x : Chain (F.tensor G)), IsDeg p α → IsChainDeg (p + q + 1) x →
      boundary G (cellCap A p (q + 1) F G α x) =
        cellCap A (p + 1) q F G (coboundary F α) x +
          cellCap A p q F G α (boundary (F.tensor G) x) := by sorry

end TransvCZAlmostGood
