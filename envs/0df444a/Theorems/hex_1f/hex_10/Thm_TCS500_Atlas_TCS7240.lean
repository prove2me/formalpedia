-- Prove2me | Theorems.hex_1f.hex_10.Thm_TCS500_Atlas_TCS7240
-- name    : TCS500.Atlas.TCS7240
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:57.222388+00:00
-- url     : https://prove2.me/theorems/1f1083f4-a413-59ac-87ec-5eb42dd7d4cb
-- title:
--   Output-polynomial vertex enumeration (TCS-7240)
-- statement:
--   Do there exist a uniform deterministic algorithm $A$ and a polynomial $p$ such that, for every rational matrix $M$ and rational vector $b$ for which
--
--
--   $$
--
--   P=\{x\in\mathbb R^d:Mx\leq b\}
--
--   $$
--
--
--   is bounded, $A$ lists every vertex of $P$ exactly once and halts in at most $p(N+S)$ bit operations? Here $N$ is the complete binary input length and $S$ is the length of the required exact vertex list in the canonical encoding below. The dimension $d$ is part of the input. Empty, lower-dimensional and degenerate polytopes are included.
--
--   The input consists of integers $m,d\geq1$, an explicitly listed matrix $M\in\mathbb Q^{m\times d}$ and vector $b\in\mathbb Q^m$. The inequality $Mx\leq b$ is coordinatewise. Every rational is represented by a signed integer numerator and a positive denominator in binary, in lowest terms, with no leading zeros; zero has numerator zero and denominator one. Fixed delimiters separate dimensions, entries and rows. The input length $N$ includes all these symbols. Dimensions are unbounded, and no rank, sparsity, integrality or conditioning restriction is imposed.
--
--   A polyhedron is a set described by finitely many closed linear inequalities. The promise here is that it is bounded: there exists a finite real number $B$ such that $\|x\|_2\leq B$ for every $x\in P$. An empty set satisfies this promise. The number $B$ is neither supplied nor assumed to have a given value. A bounded polyhedron is called a polytope. Redundant inequalities, repeated inequalities and a non-full-dimensional affine hull are allowed; no nondegeneracy or general-position promise is made.
--
--   A vertex is an extreme point. A vector $v\in P$ is a vertex if, for all $x,y\in P$, the equality $v=(x+y)/2$ implies $x=y=v$. Every vertex of a rational polyhedron is rational. The output must contain the coordinate vector of each distinct vertex, exactly once, in arbitrary order, with all $d$ coordinates in the same reduced rational encoding. It ends with a fixed end marker. An empty polytope produces only that marker. A singleton produces its unique point even if its affine dimension is zero.
--
--   Define $S$ as the sum of the canonical lengths of the distinct required coordinate vectors, including fixed separators and the end marker. Permuting the list does not change its length. Extra padding, duplicate vectors, alternative descriptions of the same vertex and extraneous certificates do not enlarge $S$. At a vertex, a full-rank selection of active equations determines its coordinates; Cramer’s rule bounds their binary lengths by a polynomial in $N$. Thus every individual output has polynomial length even though the number of outputs can be exponential.
--
--   Use a deterministic multitape Turing machine with bit-operation cost, no advice and no oracle. The same finite program and the same polynomial $p$ must work for every input satisfying the boundedness promise. Arithmetic precision, preprocessing, writing all coordinates, duplicate handling and the final termination signal are charged. The bound is on total time from start to termination. No polynomial-delay, incremental-polynomial-time or input-polynomial-working-space requirement is added. The algorithm may use space up to its total time bound. Its behavior outside the boundedness promise is immaterial; malformed encodings can be rejected.
--
--   Give a complete mathematically correct proof checked in Lean that such an algorithm and polynomial exist, or a proof in Lean of their nonexistence. A positive proof must establish exactness of every rational output, completeness, absence of duplicates, termination and one uniform $p(N+S)$ bit bound for all bounded rational input polyhedra, including the empty and lower-dimensional cases.
--
--   A negative proof must rule out every correct uniform deterministic enumerator with every polynomial total input-plus-output bound. It is not enough to exhibit an input on which a particular pivot rule or intermediate-representation algorithm is slow. A conditional hardness theorem under an unproved complexity assumption is partial progress on this unconditional existence question. Approximate vertices, a fixed dimension, bounded branch-width, nondegeneracy, or enumeration measured against all bases or all arrangement intersections does not meet the full criterion.
-- source:
--   TCS-7240, Output-polynomial vertex enumeration, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7240. Arne C. Reimers; Leen Stougie Polynomial time vertex enumeration of convex polytopes of bounded branch-width, arXiv:1404.5584v2, submitted 9 July 2016, manuscript dated 12 July; abstract and §§1–2 distinguish bounded rational polytopes from general unbounded polyhedra and state total input-plus-output complexity. https://arxiv.org/abs/1404.5584v2. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Algorithms.lean (Atlas500.GroupC.TCS7240).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS7240 :
    Atlas500.GroupC.TCS7240 := by sorry
