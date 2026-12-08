-- Prove2me | Theorems.hex_1b.hex_86.Thm_TCS500_Atlas_TCS6573
-- name    : TCS500.Atlas.TCS6573
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:22.654114+00:00
-- url     : https://prove2.me/theorems/1b865129-a144-5ba3-b096-62170df9cee4
-- title:
--   Polynomial Hirsch conjecture (TCS-6573)
-- statement:
--   Is the following proposition true? There exist a real constant $C>0$ and an integer $k\ge1$ such that for every integer $d\ge1$ and every nonempty, full-dimensional, pointed convex polyhedron $P\subseteq\mathbb R^d$, writing $n$ for its number of facets,
--
--
--   $$
--
--   \operatorname{diam}G(P)\le C(n+d)^k?
--
--   $$
--
--
--   The same $C$ and $k$ must work for all dimensions, all facet counts and all real coefficients defining $P$. Both bounded and unbounded polyhedra are included.
--
--   A polyhedron is a set $P=\{x\in\mathbb R^d:Ax\le b\}$, where $A$ is a real matrix with finitely many rows, $b$ is a real vector of matching length and inequalities are coordinatewise. Its affine hull is the smallest affine subspace containing it. Full-dimensional means this affine hull is $\mathbb R^d$; a polyhedron in a larger ambient space is considered in its own affine hull.
--
--   Pointed means that there are no $x\in P$ and nonzero $v\in\mathbb R^d$ for which $x+tv\in P$ for every $t\in\mathbb R$. A nonempty pointed polyhedron has at least one vertex. A bounded polyhedron is called a polytope.
--
--   A nonempty proper face is a set $P\cap\{x:a\cdot x=\beta\}$, where $a\ne0$, the dot denotes the usual real inner product and $a\cdot x\le\beta$ for all $x\in P$. Face dimension means the dimension of its affine hull. A facet is a face of dimension $d-1$; $n$ counts the distinct geometric facets, not duplicate or redundant rows of a chosen inequality description. A vertex is a face consisting of one point.
--
--   The undirected graph $G(P)$ has the vertices of $P$ as its graph vertices. Two distinct vertices are adjacent exactly when the segment joining them is a one-dimensional face. Such a segment is a bounded edge. An unbounded one-dimensional face contributes no new graph vertex and no edge to infinity.
--
--   A graph path is a finite sequence of vertices with successive terms adjacent, and its length is its number of edges. Distance is the minimum path length between a pair of vertices, and diameter is the largest such distance. These polyhedral graphs are finite, nonempty and connected; a graph with one vertex has diameter zero. Distances count edges of unit cost, not their Euclidean lengths.
--
--   The coefficients may be arbitrary real numbers, and no simplicity, general-position or nondegeneracy hypothesis is imposed. The constants cannot depend on coordinate values or an encoding length. Paths may use edges in either direction; no objective function, monotonicity condition or algorithm for finding a path is specified. Polynomiality requires one exponent independent of dimension.
--
--   Give a complete mathematically correct proof checked in Lean of the displayed proposition or its logical negation. A positive proof must supply universal $C>0$ and integer $k\ge1$ and cover every permitted polyhedron and vertex pair. A negative proof must show that for every real $C>0$ and every integer $k\ge1$, some permitted $d$-dimensional polyhedron with $n$ facets has a pair of vertices at graph distance greater than $C(n+d)^k$. Refuting one fixed linear expression, requiring a long path under one pivot rule, or bounding a different notion of distance is insufficient. This binary existence question has no numerical approximation tolerance.
-- source:
--   TCS-6573, Polynomial Hirsch conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6573. ETH Zürich, Institute of Theoretical Computer Science Geometry: Combinatorics and Algorithms 2025 — Chapter 10, Convex Polytopes, Inherited reference; Section 10.4.1, printed p. 173, explains simplex geometry and explicitly states the surviving polynomial Hirsch problem for bounded polytopes https://ti.inf.ethz.ch/ew/courses/Geo25/lecture/gca25-10.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Geometry.lean (Atlas500.B.tcs6573).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS6573 :
    Atlas500.B.tcs6573 := by sorry
