-- Prove2me | Theorems.hex_32.hex_db.Thm_OpenProblems_QEDE076_exists_jigsaw_numAssemblies_le_four
-- name    : OpenProblems.QEDE076.exists_jigsaw_numAssemblies_le_four
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:34:03.917435+00:00
-- url     : https://prove2.me/theorems/32dbe3dd-fdcd-5b10-997f-5da82245416f
-- title:
--   Uniquely assembling jigsaw with O(sqrt n) edge types
-- statement:
--   Is there a constant $C$ such that for every $n \ge 1$ there is an $n\times n$ jigsaw with at most $C\sqrt n$ edge types having **at most** four assemblies?
--
--   An $n\times n$ jigsaw with $k$ edge types assigns to each internal edge of the grid a type in $[k]$ and an orientation (which side carries the tab); border edges are flat. Its pieces are the $n^2$ unit squares, each a distinct physical object carrying its four (type, tab/blank) labels up to rotation. An assembly places all pieces bijectively on the cells, each turned by a multiple of $90^\circ$, so that every internal edge joins a tab and a blank of the same type and all flat edges lie on the border.
--
--   Every jigsaw has at least four assemblies — the four rotations of the solved one — so "at most four" says exactly that the assembly is unique up to rotation, and this statement is the upper-bound half of QED-E076: $k(n) = O(\sqrt n)$.
--
--   What is known: a uniquely assembling jigsaw has all $n^2$ pieces carrying different labels, which forces $n \le (2k+1)^2$, so $k(n) = \Omega(\sqrt n)$ and the exponent $1/2$ cannot be improved. In the other direction, a jigsaw whose internal edges all carry different types assembles uniquely with $k = 2n(n-1)$ — each type then occurs on exactly two sides, so every edge matched in an assembly is an edge of the solved grid — and for random jigsaws uniqueness sets in only at $k = \Theta(n)$ (Martinsson, *A linear threshold for uniqueness of solutions to random jigsaw puzzles*). A construction at $k = O(\sqrt n)$ must be close to a perfect packing of the $n^2$ pieces into the $(2k+1)^4 = O(n^2)$ available label quadruples, so a random or generic labelling will not do.
--
--   One family can be ruled out. Suppose the label (type together with orientation) of the horizontal edge between rows $i$ and $i+1$ depends only on $i$, and the label of the vertical edge between columns $j$ and $j+1$ only on $j$. Then all pieces of a column carry the same pair of vertical labels, and permuting whole columns keeps every horizontal edge matched, so an assembly is exactly a trail through the digraph on the $2k$ labels whose arcs are the consecutive pairs $(v(j-1), v(j))$ — one arc per column, distinct because the pieces are distinct. Uniqueness of the assembly forces uniqueness of that Eulerian trail, and by the BEST theorem a vertex of out-degree at least three admits several of them; so all out-degrees are at most two, there are at most $4k$ arcs, and $k = \Omega(n)$. A construction achieving $O(\sqrt n)$ must couple the two directions.
-- source:
--   QED open problem QED-E076, https://floration.github.io/QED/#QED-E076. Open: the upper-bound half of the problem, after the bound of four from below, which holds for every jigsaw, is removed.

import Mathlib
import Definitions.hex_10.hex_f2.Def_QED_E076

namespace OpenProblems.QEDE076

theorem exists_jigsaw_numAssemblies_le_four :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, (k : ℝ) ≤ C * Real.sqrt (n : ℝ) ∧
      ∃ side : Cell n → Fin 4 → Label k, Valid side ∧ numAssemblies side ≤ 4 := by sorry

end OpenProblems.QEDE076
