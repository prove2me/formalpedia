-- Prove2me | Theorems.hex_11.hex_53.Thm_BrownOzawa517_compact_iff_approx
-- name    : BrownOzawa517.compact_iff_approx
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:53:45.402486+00:00
-- url     : https://prove2.me/theorems/1153da8e-e946-51f5-9cc7-fd355809473e
-- title:
--   Amenable action on a compact space iff compact-range approximation
-- statement:
--   For every group $G$: `HasCompactAmenableAction G` holds if and only if `CompactRangeApprox G` (a condition on $G$ alone, with no compactification). `HasCompactAmenableAction G`: $G$ acts by homeomorphisms on some nonempty compact Hausdorff space $Y$ (in the same universe as $G$) with `AmenableAction G Y`. `CompactRangeApprox G`: for every finite $F \subseteq G$ and $\varepsilon > 0$ there are $m : G \to \mathrm{Prob}(G)$ and a compact $K \subseteq \mathrm{Prob}(G)$ with $m(G) \subseteq K$ and $\|m(st) - s.m(t)\|_1 < \varepsilon$ for all $s \in F$, $t \in G$. `AmenableAction G X` (for a group $G$ acting on a topological space $X$): for every finite $F \subseteq G$ and $\varepsilon > 0$ there is a norm-continuous $m : X \to \mathrm{Prob}(G)$ with $\|m(s \cdot x) - s.m(x)\|_1 < \varepsilon$ for all $s \in F$ and all $x \in X$. $\mathrm{Prob}(G)$ is the set of probability vectors in $\ell^1(G)$ with the $\ell^1$ metric, and $s.\mu$ is the left translate $(s.\mu)(t) = \mu(s^{-1} t)$.
--
--   _Role:_ This covers the amenable-action part of Theorem 5.1.7: a discrete group acts amenably on some compact Hausdorff space if and only if it acts amenably on its Stone–Čech compactification $\beta G$, together with an equivalent criterion stated on $G$ itself. The clauses of Theorem 5.1.7 about exactness of C\*-algebras are not formalised here.
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Theorem 5.1.7 (amenable-action conditions only). Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Theorem 5.1.7 (amenable-action conditions)

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.hex_86.hex_19.Def_BrownOzawa_BrownOzawa517

universe u v

open BrownOzawa517
variable {G : Type u} [Group G]
variable [TopologicalSpace G] [DiscreteTopology G]
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]

theorem BrownOzawa517.compact_iff_approx (G : Type u) [Group G] :
    HasCompactAmenableAction G ↔ CompactRangeApprox G := by sorry
