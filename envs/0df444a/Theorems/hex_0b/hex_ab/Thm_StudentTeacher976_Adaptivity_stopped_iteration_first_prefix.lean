-- Prove2me | Theorems.hex_0b.hex_ab.Thm_StudentTeacher976_Adaptivity_stopped_iteration_first_prefix
-- name    : StudentTeacher976.Adaptivity.stopped_iteration_first_prefix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T13:14:07.485463+00:00
-- url     : https://prove2.me/theorems/0bab5c0b-7496-5192-8d19-4a6ea36ff5f5
-- title:
--   A stopped iteration is the first stopping prefix of the original orbit
-- statement:
--   Let $X$ be any state type, let $F:X\to X$ be a transition function, let $C:X\to\{0,1\}$ be a stopping predicate, and let $s\in X$. Define the stopped transition by retaining a state satisfying $C$ and otherwise applying $F$. For every budget $t\ge0$, there is an index $j\le t$ such that
--
--   $$S^t(s)=F^j(s),\qquad\forall k<j:\ C(F^k(s))=\mathrm{false},$$
--
--   and either $j=t$ or $C(F^j(s))=\mathrm{true}$. Thus the stopped process returns the first stopping state of the original orbit within the budget, or its budget endpoint. No finiteness, decidable equality, computational or oracle hypothesis on the state type or transition is needed. The zero-budget case is included. This is the abstract bounded-simulation prefix argument used by the source's terminal-status procedure.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21 bounded fixed-teacher simulation and Algorithm1 terminal acceptance/rejection. General state-transition form of the first-terminal-state prefix argument underlying that bounded execution.

import Mathlib.Logic.Function.Iterate
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.stopped_iteration_first_prefix {α : Type} (F : α → α) (C : α → Bool) (s : α) (t : ℕ) :
    let S : α → α := fun z => if C z then z else F z
    ∃ j≤t, S^[t] s = F^[j] s ∧
      (j=t ∨ C (F^[j] s)=true) ∧
      ∀ k<j,C (F^[k] s)=false := by sorry
