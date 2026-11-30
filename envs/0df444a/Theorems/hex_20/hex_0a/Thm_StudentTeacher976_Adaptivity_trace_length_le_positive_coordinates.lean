-- Prove2me | Theorems.hex_20.hex_0a.Thm_StudentTeacher976_Adaptivity_trace_length_le_positive_coordinates
-- name    : StudentTeacher976.Adaptivity.trace_length_le_positive_coordinates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:31:42.15255+00:00
-- url     : https://prove2.me/theorems/200a999a-90e1-54c2-90ff-f3e04786f9ad
-- title:
--   Actual teacher trace length is bounded by the positive coordinate count
-- statement:
--   Let $W$ be a witness presentation, and let $f$ have the prescribed $(n,k,q)$ tuple-student shape with $q\ge1$. Let $X$ be a tuple of $k$ words of length $n$. For every prefix budget $t\le k$, its actual fixed-teacher trace satisfies
--
--   $$
--   |\operatorname{Trace}_{W,f,q}(X,t)|
--   \le\bigl|\{j<|X|:\exists w\;\operatorname{ValidWitness}_W(X_j,w)\}\bigr|.
--   $$
--
--   The right-hand side counts positive coordinate positions; repeated input words at different coordinates are counted separately. No winning, uniform-computation, or hardness assumption is required.
--
--   The source teacher always names a positive coordinate, and normalization preserves every witness it has supplied. Thus a nonterminal reply consumes a new positive coordinate. In particular, if fewer than $k$ coordinates are positive, the fixed teacher gives fewer than $k$ replies even without the student's universal-history winning condition.
--
--   The positive-coordinate count is semantic; no efficient procedure for computing it is asserted.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p.20, normalization retaining all teacher-supplied witnesses and the fixed teacher selecting an uncovered positive coordinate. Derived positive-coordinate refinement of the operational trace bound, without the source winning premise.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open scoped Classical

theorem StudentTeacher976.Adaptivity.trace_length_le_positive_coordinates {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) (X : List Word) (hX : TupleShape n k X)
    (t : ℕ) (ht : t≤k) :
    (fixedTrace W f q X t).length≤
      ((Finset.range X.length).filter fun j=>∃w,ValidWitness W (X.getD j []) w).card := by sorry
