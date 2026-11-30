-- Prove2me | Theorems.hex_30.hex_6a.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_short
-- name    : StudentTeacher976.Adaptivity.fixed_teacher_trace_short
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:15:40.653456+00:00
-- url     : https://prove2.me/theorems/306ae91d-476a-53e7-a77e-38ac62a88885
-- title:
--   A winning normalized game receives fewer replies than its round budget
-- statement:
--   Let $W$ be a witness presentation, let $f$ have the source tuple-student shape on $k$ words of length $n$ with $q$ simultaneous queries, and suppose its normalization wins in $k$ rounds against every legal full reply history. Let $X$ be any $k$-tuple of $n$-bit words. Use the fixed teacher that chooses the least uncovered positive coordinate and its lexicographically least witness, and copies its reply to all parallel queries.
--
--   Then its actual causal execution produces strictly fewer than $k$ nonterminal replies:
--
--   $$
--   |\operatorname{Trace}_{W,f,q,X}(k)|<k.
--   $$
--
--   The trace stops after the first terminal teacher result; no artificial later replies are appended. The assertion requires no computational restriction on $f$, no decision-hardness assumption, no exact-size fixed point, and no positivity assumption on all words of $X$.
--
--   This is the run-length fact used in Claim3.1 on source p.20 and in Algorithm1's bounded simulation on p.21. Each actual reply addresses one coordinate; the strict bound is the premise needed to find a coordinate omitted by the teacher.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p20 fixed-teacher setup and Claim3.1 proof: a winning k-round run receives at most k-1 counterexamples; p21 Algorithm1 bounded simulation. Exact operational run-length lemma, independent of student computability.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.fixed_teacher_trace_short {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (X : List Word) (hX : TupleShape n k X)
    (hfshape : TupleStudentShape W n k q f)
    (hwin : TupleStudentWins W n k q (normalize W f)) :
    (fixedTrace W f q X k).length < k := by sorry
