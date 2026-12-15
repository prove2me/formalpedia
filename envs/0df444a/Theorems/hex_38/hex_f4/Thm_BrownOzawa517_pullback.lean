-- Prove2me | Theorems.hex_38.hex_f4.Thm_BrownOzawa517_pullback
-- name    : BrownOzawa517.pullback
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:53:41.910484+00:00
-- url     : https://prove2.me/theorems/38f4a81c-158e-53e1-a097-6753f9333b3a
-- title:
--   Amenable actions pull back along equivariant maps
-- statement:
--   Let $G$ act on topological spaces $X$ and $Y$, and let $f : X \to Y$ be continuous and $G$-equivariant. If `AmenableAction G Y`, then `AmenableAction G X`. `AmenableAction G X` (for a group $G$ acting on a topological space $X$): for every finite $F \subseteq G$ and $\varepsilon > 0$ there is a norm-continuous $m : X \to \mathrm{Prob}(G)$ with $\|m(s \cdot x) - s.m(x)\|_1 < \varepsilon$ for all $s \in F$ and all $x \in X$. $\mathrm{Prob}(G)$ is the set of probability vectors in $\ell^1(G)$ with the $\ell^1$ metric, and $s.\mu$ is the left translate $(s.\mu)(t) = \mu(s^{-1} t)$.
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

theorem BrownOzawa517.pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] (f : X → Y) (hf : Continuous f)
    (he : ∀ s : G, ∀ x, f (s • x) = s • f x) (h : AmenableAction G Y) :
    AmenableAction G X := by sorry
