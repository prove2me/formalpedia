-- Prove2me | Theorems.hex_31.hex_1b.Thm_BourgainUnion_Euclidean_Route_extension_compactness
-- name    : BourgainUnion.Euclidean.Route.extension_compactness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:19.800274+00:00
-- url     : https://prove2.me/theorems/311bde04-11b1-4613-bb82-f91ad9b65906
-- title:
--   Pairwise extension bounds pass from finite subsets to the whole space
-- statement:
--   Let $X$ be a pseudometric space, $A\subseteq X$ nonempty, $f:X\to\ell_2$ and $c:X\times X\to\mathbb R$. Suppose that for every finite $S\subseteq X$ there is $F_S:X\to\ell_2$ with $F_S=f$ on $A\cap S$ and $\|F_S(x)-F_S(y)\|\le c(x,y)$ for all $x,y\in S$. Then there is one $F:X\to\ell_2$ with $F=f$ on $A$ and
--   $$\|F(x)-F(y)\|\le c(x,y)\qquad(x,y\in X).$$
--
--   This is the compactness principle behind the reduction to finite spaces (Section 2.1 and Appendix C): all values lie in closed balls of $\ell_2$, which are compact for the coordinatewise (weak) topology, and each constraint is closed there; Tychonoff's theorem then gives a global extension. It transfers the finite extension bounds of Lemma 1.5 and of Appendix B to arbitrary metric spaces.
-- source:
--   Dimitar Chakarov, Sepideh Mahabadi, Yury Makarychev, Ali Vakilian, Bourgain's Theorem for a Union of Euclidean Metric Spaces, STOC 2027 submission #699 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/699.pdf, Section 2.1 "Reduction to finite spaces", p. 5, and Appendix C (Lemma C.1 and the following paragraph), pp. 32–33

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

namespace BourgainUnion.Euclidean.Route

/-- Compactness (the extension form of Lemma C.1): pairwise bounds on an extension that can be met
on every finite subset can be met on the whole space. -/
theorem extension_compactness {X : Type*} [PseudoMetricSpace X] (A : Set X) (hA : A.Nonempty)
    (f : X → H2) (c : X → X → ℝ)
    (hfin : ∀ S : Finset X, ∃ F : X → H2, Set.EqOn F f (A ∩ ↑S) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ c x y) :
    ∃ F : X → H2, Set.EqOn F f A ∧ ∀ x y, dist (F x) (F y) ≤ c x y := by sorry

end BourgainUnion.Euclidean.Route
