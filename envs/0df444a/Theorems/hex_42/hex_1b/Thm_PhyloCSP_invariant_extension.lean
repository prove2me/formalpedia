-- Prove2me | Theorems.hex_42.hex_1b.Thm_PhyloCSP_invariant_extension
-- name    : PhyloCSP.invariant_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:39:54.101597+00:00
-- url     : https://prove2.me/theorems/421be151-3029-5235-99c4-1c94914fc0ef
-- title:
--   A consistent transformation extends to an invariant random tree on the Fraïssé limit
-- statement:
--   Let $F$ be a consistent tree transformation, i.e. a family of laws $F_S(T,\cdot)$ assigning to every finite leaf set $S$ and every input binary tree $T$ on $S$ a probability distribution over output patterns on $S$, compatible with restriction and relabeling. Let $\mathbb Z$ be the leaf set of the concrete Fraïssé limit $\mathcal F$ of finite binary trees, with rooted-triplet relation $C$.
--
--   Then there is a probability measure $\mu$ on ternary relations $D$ on $\mathbb Z$ such that:
--
--   1. $\mu$ is a transformation of $\mathcal F$: $\mu$-almost every $D$ is a binary tree structure on $\mathbb Z$;
--   2. $\mu$ is invariant under $\mathrm{Aut}(\mathcal F)$: for every automorphism $g$ the relation $gD(a;b,c)=D(g^{-1}a;g^{-1}b,g^{-1}c)$ has the same law as $D$;
--   3. $\mu$ realizes $F$: for every finite set $S$, injection $x : S \hookrightarrow \mathbb Z$, and input tree $T$ on $S$ equal to the restriction of $C$ along $x$, and every output pattern $R$ on $S$,
--   $$
--   \mu\{D : D(x_a;x_b,x_c)=R(a;b,c)\ \text{for all } a,b,c\in S\} = F_S(T, R).
--   $$
--
--   This is the step of Section 7 (the converse direction of Proposition 7.7, via the compactness construction of Proposition 7.8 as used in Section 7.4) that turns a consistent family of finite laws into one random tree structure on the universal tree. The construction combines Kolmogorov's extension theorem with the homogeneity of $\mathcal F$, which makes the finite marginals automorphism invariant.
--
--   **Formalization Note** Patterns are Boolean ternary relations with the tree property. "Consistent" is the platform predicate `PhyloCSP.Consistent`.
-- source:
--   Makarychev, Approximation Algorithms for Satisfiable Phylogenetic CSPs, STOC 2027 submission #1123, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1123.pdf, Definition 7.6, Propositions 7.7-7.8 (pp. 20-22) and the compactness construction for consistent transformations, Section 7.4 (p.24)

import Mathlib
import Definitions.hex_35.hex_0c.Def_PhyloCSP_Consistent
import Definitions.hex_5f.hex_65.Def_PhyloCSP_TransformationOfF

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP

theorem invariant_extension (F : TreeTransformation) (hF : Consistent F) :
    ∃ μ : Measure (Z → Z → Z → Bool), IsTransformationOfF μ ∧ IsAutInvariant μ ∧
      ∀ (S : Finset ℕ) (x : ↥S ↪ Z) (T : Pattern ↥S),
        (∀ a b c, T.1 a b c = fraisseRel (x a) (x b) (x c)) →
        ∀ R : Pattern ↥S,
          μ {D | ∀ a b c, D (x a) (x b) (x c) = R.1 a b c} = F.law S T R := by sorry

end PhyloCSP
